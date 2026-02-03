import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section

open MeasureTheory Real Complex Topology Filter
open scoped FourierTransform

def IsWiener (f : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Integrable g volume ∧ f = 𝓕⁻ g

theorem is_wiener_add {f g : ℝ → ℂ} (hf : IsWiener f) (hg : IsWiener g) : IsWiener (f + g) := by
  rcases hf with ⟨u, hu, rfl⟩
  rcases hg with ⟨v, hv, rfl⟩
  refine ⟨u + v, hu.add hv, ?_⟩
  ext x
  simp only [Pi.add_apply]
  rw [← VectorFourier.fourierIntegral_add]
  · exact Real.continuous_fourierChar
  · exact Continuous.neg continuous_inner
  · exact hu
  · exact hv

theorem is_wiener_mul {f g : ℝ → ℂ} (hf : IsWiener f) (hg : IsWiener g) : IsWiener (f * g) := by
  rcases hf with ⟨u, hu, rfl⟩
  rcases hg with ⟨v, hv, rfl⟩
  refine ⟨u ⋆[volume] v, hu.convolution hv, ?_⟩
  ext x
  simp only [Pi.mul_apply, FourierTransform.fourierInv_eq_fourier_neg]
  rw [← Real.fourier_mul_convolution_eq hu hv]
  · rfl
  · sorry
  · sorry

@[ext]
structure WienerAlgebra extends BoundedContinuousFunction ℝ ℂ where
  is_wiener : IsWiener toFun

def IsStationary (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ Tendsto (deriv f) atTop (𝓝 0) ∧ Tendsto (deriv f) atBot (𝓝 0)

theorem is_stationary_add {f g : ℝ → ℂ} (hf : IsStationary f) (hg : IsStationary g) : IsStationary (f + g) := by
  constructor
  · exact hf.1.add hg.1
  · constructor
    · rw [deriv_add (hf.1.differentiable (by simp)).differentiableAt (hg.1.differentiable (by simp)).differentiableAt]
      exact Filter.Tendsto.add hf.2.1 hg.2.1
    · rw [deriv_add (hf.1.differentiable (by simp)).differentiableAt (hg.1.differentiable (by simp)).differentiableAt]
      exact Filter.Tendsto.add hf.2.2 hg.2.2

theorem is_stationary_mul {f g : ℝ → ℂ} (bf : BoundedContinuousFunction ℝ ℂ) (bg : BoundedContinuousFunction ℝ ℂ)
  (hf : IsStationary f) (hg : IsStationary g) (heqf : f = bf) (heqg : g = bg) : IsStationary (f * g) := by
  constructor
  · exact hf.1.mul hg.1
  · constructor
    · rw [deriv_mul (hf.1.differentiable (by simp)).differentiableAt (hg.1.differentiable (by simp)).differentiableAt]
      have lim_f_deriv : Tendsto (deriv f) atTop (𝓝 0) := hf.2.1
      have lim_g_deriv : Tendsto (deriv g) atTop (𝓝 0) := hg.2.1
      have f_bdd : IsBounded (Metric.range f) := by rw [heqf]; exact bf.bounded_range
      have g_bdd : IsBounded (Metric.range g) := by rw [heqg]; exact bg.bounded_range
      apply Filter.Tendsto.add
      · apply Filter.Tendsto.mul_zero_isBounded lim_f_deriv g_bdd
      · apply Filter.Tendsto.mul_zero_isBounded' f_bdd lim_g_deriv
    · rw [deriv_mul (hf.1.differentiable (by simp)).differentiableAt (hg.1.differentiable (by simp)).differentiableAt]
      have lim_f_deriv : Tendsto (deriv f) atBot (𝓝 0) := hf.2.2
      have lim_g_deriv : Tendsto (deriv g) atBot (𝓝 0) := hg.2.2
      have f_bdd : IsBounded (Metric.range f) := by rw [heqf]; exact bf.bounded_range
      have g_bdd : IsBounded (Metric.range g) := by rw [heqg]; exact bg.bounded_range
      apply Filter.Tendsto.add
      · apply Filter.Tendsto.mul_zero_isBounded lim_f_deriv g_bdd
      · apply Filter.Tendsto.mul_zero_isBounded' f_bdd lim_g_deriv

lemma wienerAlgebra_toBCF_injective : Function.Injective WienerAlgebra.toBoundedContinuousFunction :=
  fun x y h => by cases x; cases y; congr; exact h

instance : Add WienerAlgebra where
  add f g := ⟨f.1 + g.1, is_wiener_add f.is_wiener g.is_wiener⟩

instance : Zero WienerAlgebra where
  zero := ⟨0, ⟨0, integrable_zero _ _ _, by simp (config := {failIfUnchanged := false}) [FourierTransform.fourierInv_zero]⟩⟩

instance : Neg WienerAlgebra where
  neg f := ⟨-f.1, by
    rcases f.is_wiener with ⟨g, hg, h_eq⟩
    refine ⟨-g, hg.neg, ?_⟩
    change -f.toFun = _
    rw [h_eq]
    ext x
    simp only [Pi.neg_apply]
    rw [← VectorFourier.fourierIntegral_neg]
    · exact Real.continuous_fourierChar
    · exact Continuous.neg continuous_inner
  ⟩

instance : AddCommGroup WienerAlgebra where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := fun a b => a + -b
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun a b c => wienerAlgebra_toBCF_injective (add_assoc a.1 b.1 c.1)
  zero_add := fun a => wienerAlgebra_toBCF_injective (zero_add a.1)
  add_zero := fun a => wienerAlgebra_toBCF_injective (add_zero a.1)
  add_comm := fun a b => wienerAlgebra_toBCF_injective (add_comm a.1 b.1)
  neg_add_cancel := fun a => wienerAlgebra_toBCF_injective (neg_add_cancel a.1)

instance : Mul WienerAlgebra where
  mul f g := ⟨f.1 * g.1, is_wiener_mul f.is_wiener g.is_wiener⟩

instance : NonUnitalCommRing WienerAlgebra where
  mul := (· * ·)
  mul_assoc := fun a b c => wienerAlgebra_toBCF_injective (mul_assoc a.1 b.1 c.1)
  mul_comm := fun a b => wienerAlgebra_toBCF_injective (mul_comm a.1 b.1)
  left_distrib := fun a b c => wienerAlgebra_toBCF_injective (left_distrib a.1 b.1 c.1)
  right_distrib := fun a b c => wienerAlgebra_toBCF_injective (right_distrib a.1 b.1 c.1)
  zero_mul := fun a => wienerAlgebra_toBCF_injective (zero_mul a.1)
  mul_zero := fun a => wienerAlgebra_toBCF_injective (mul_zero a.1)

instance : Module ℝ WienerAlgebra where
  smul c f := ⟨c • f.1, by
    rcases f.is_wiener with ⟨g, hg, h_eq⟩
    refine ⟨c • g, hg.smul c, ?_⟩
    change c • f.toFun = _
    rw [h_eq]
    ext x
    simp only [Pi.smul_apply, FourierTransform.fourierInv_smul]
    rw [← VectorFourier.fourierIntegral_const_smul]
    rfl
  ⟩
  one_smul := fun f => wienerAlgebra_toBCF_injective (one_smul ℝ f.1)
  mul_smul := fun x y f => wienerAlgebra_toBCF_injective (mul_smul x y f.1)
  smul_zero := fun x => wienerAlgebra_toBCF_injective (smul_zero x)
  smul_add := fun x f g => wienerAlgebra_toBCF_injective (smul_add x f.1 g.1)
  add_smul := fun x y f => wienerAlgebra_toBCF_injective (add_smul x y f.1)
  zero_smul := fun f => wienerAlgebra_toBCF_injective (_root_.zero_smul _ f.1)

instance : IsScalarTower ℝ WienerAlgebra WienerAlgebra where
  smul_assoc := fun x f g => wienerAlgebra_toBCF_injective (smul_assoc x f.1 g.1)

instance : SMulCommClass ℝ WienerAlgebra WienerAlgebra where
  smul_comm := fun x f g => wienerAlgebra_toBCF_injective (smul_comm x f.1 g.1)


@[ext]
structure StationaryWienerAlgebra extends WienerAlgebra where
  is_stationary : IsStationary toFun

lemma stationary_injective : Function.Injective StationaryWienerAlgebra.toWienerAlgebra :=
  fun x y h => by cases x; cases y; congr; exact h

instance : Add StationaryWienerAlgebra where
  add f g := ⟨f.1 + g.1, is_stationary_add f.is_stationary g.is_stationary⟩

instance : Zero StationaryWienerAlgebra where
  zero := ⟨0, ⟨contDiff_const,
    by simp (config := {failIfUnchanged := false}) only [Pi.zero_apply, deriv_const']; exact tendsto_const_nhds,
    by simp (config := {failIfUnchanged := false}) only [Pi.zero_apply, deriv_const']; exact tendsto_const_nhds⟩⟩

instance : Neg StationaryWienerAlgebra where
  neg f := ⟨-f.1, ⟨f.is_stationary.1.neg,
    by
      simp (config := {failIfUnchanged := false}) only [Pi.neg_apply]
      rw [Filter.Tendsto.neg_iff]
      simp (config := {failIfUnchanged := false}) only [neg_zero]
      convert f.is_stationary.2.1 using 1
      ext x; rw [deriv_neg]
      exact (f.is_stationary.1.differentiable (by simp)).differentiableAt,
    by
      simp (config := {failIfUnchanged := false}) only [Pi.neg_apply]
      rw [Filter.Tendsto.neg_iff]
      simp (config := {failIfUnchanged := false}) only [neg_zero]
      convert f.is_stationary.2.2 using 1
      ext x; rw [deriv_neg]
      exact (f.is_stationary.1.differentiable (by simp)).differentiableAt⟩⟩

instance : AddCommGroup StationaryWienerAlgebra where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := fun a b => a + -b
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun a b c => stationary_injective (add_assoc a.toWienerAlgebra b.toWienerAlgebra c.toWienerAlgebra)
  zero_add := fun a => stationary_injective (zero_add a.toWienerAlgebra)
  add_zero := fun a => stationary_injective (add_zero a.toWienerAlgebra)
  add_comm := fun a b => stationary_injective (add_comm a.toWienerAlgebra b.toWienerAlgebra)
  neg_add_cancel := fun a => stationary_injective (neg_add_cancel a.toWienerAlgebra)

instance : Mul StationaryWienerAlgebra where
  mul f g := ⟨f.1 * g.1, is_stationary_mul f.toBoundedContinuousFunction g.toBoundedContinuousFunction f.is_stationary g.is_stationary rfl rfl⟩

instance : NonUnitalCommRing StationaryWienerAlgebra where
  mul := (· * ·)
  mul_assoc := fun a b c => stationary_injective (mul_assoc a.1 b.1 c.1)
  mul_comm := fun a b => stationary_injective (mul_comm a.1 b.1)
  left_distrib := fun a b c => stationary_injective (left_distrib a.1 b.1 c.1)
  right_distrib := fun a b c => stationary_injective (right_distrib a.1 b.1 c.1)
  zero_mul := fun a => stationary_injective (zero_mul a.1)
  mul_zero := fun a => stationary_injective (mul_zero a.1)

instance : Module ℝ StationaryWienerAlgebra where
  smul c f := ⟨c • f.1, ⟨f.is_stationary.1.const_smul c,
    by
      simp (config := {failIfUnchanged := false}) only [Pi.smul_apply]
      rw [← smul_zero c]
      simp_rw [deriv_const_smul c (f.is_stationary.1.differentiable (by simp)).differentiableAt]
      exact Filter.Tendsto.const_smul c f.is_stationary.2.1,
    by
      simp (config := {failIfUnchanged := false}) only [Pi.smul_apply]
      rw [← smul_zero c]
      simp_rw [deriv_const_smul c (f.is_stationary.1.differentiable (by simp)).differentiableAt]
      exact Filter.Tendsto.const_smul c f.is_stationary.2.2⟩⟩
  one_smul := fun f => stationary_injective (one_smul ℝ f.1)
  mul_smul := fun x y f => stationary_injective (mul_smul x y f.1)
  smul_zero := fun x => stationary_injective (smul_zero x)
  smul_add := fun x f g => stationary_injective (smul_add x f.1 g.1)
  add_smul := fun x y f => stationary_injective (add_smul x y f.1)
  zero_smul := fun f => stationary_injective (_root_.zero_smul _ f.1)
