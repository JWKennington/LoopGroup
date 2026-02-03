import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section

open MeasureTheory Real Complex Topology Filter
open scoped FourierTransform

/-- A function `f` is in the Wiener algebra if it is the inverse Fourier transform of an integrable function. -/
def IsWiener (f : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Integrable g volume ∧ f = 𝓕⁻ g

theorem is_wiener_add {f g : ℝ → ℂ} (hf : IsWiener f) (hg : IsWiener g) : IsWiener (f + g) := by
  sorry

theorem is_wiener_smul {c : ℂ} {f : ℝ → ℂ} (hf : IsWiener f) : IsWiener (c • f) := by
  sorry

theorem is_wiener_mul {f g : ℝ → ℂ} (hf : IsWiener f) (hg : IsWiener g) : IsWiener (f * g) := by
  sorry

/-- The Wiener Algebra on ℝ, defined as a NonUnitalSubalgebra of BoundedContinuousFunction ℝ ℂ. -/
def wienerSubalgebra : NonUnitalSubalgebra ℂ (BoundedContinuousFunction ℝ ℂ) where
  carrier := { f | IsWiener f }
  zero_mem' := sorry
  add_mem' hf hg := is_wiener_add hf hg
  mul_mem' hf hg := is_wiener_mul hf hg
  smul_mem' c f hf := is_wiener_smul hf

/-- The Wiener Algebra type. -/
abbrev WienerAlgebra := ↥wienerSubalgebra

/-- A value is "Stationary" if it corresponds to a function that is C1 and whose derivative vanishes at infinity. -/
def IsStationary (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ Tendsto (deriv f) atTop (𝓝 0) ∧ Tendsto (deriv f) atBot (𝓝 0)

theorem is_stationary_add {f g : ℝ → ℂ} (hf : IsStationary f) (hg : IsStationary g) : IsStationary (f + g) := by
  sorry

theorem is_stationary_smul {c : ℂ} {f : ℝ → ℂ} (hf : IsStationary f) : IsStationary (c • f) := by
  sorry

theorem is_stationary_mul {z w : BoundedContinuousFunction ℝ ℂ}
  (hf : IsStationary z) (hg : IsStationary w) : IsStationary (z * w) := by
  sorry

/-- The Stationary Wiener Algebra, defined as a NonUnitalSubalgebra of WienerAlgebra.
    It contains functions in WienerAlgebra that satisfy IsStationary. -/
def stationaryWienerSubalgebra : NonUnitalSubalgebra ℂ WienerAlgebra where
  carrier := { f : WienerAlgebra | IsStationary f.val }
  zero_mem' := sorry
  add_mem' {f g} hf hg := is_stationary_add hf hg
  mul_mem' {f g} hf hg := is_stationary_mul hf hg
  smul_mem' c f hf := is_stationary_smul hf

/-- The Stationary Wiener Algebra type. -/
abbrev StationaryWienerAlgebra := ↥stationaryWienerSubalgebra
