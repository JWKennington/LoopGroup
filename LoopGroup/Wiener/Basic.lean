import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open MeasureTheory Real Complex Topology Filter
open scoped FourierTransform

/-- A function `f` is in the Wiener algebra if its Fourier transform is integrable. -/
def IsWiener (f : ℝ → ℂ) : Prop :=
  Integrable (𝓕 f) volume

/-- The Wiener Algebra on ℝ, consisting of bounded continuous functions whose
    Fourier transform is integrable. -/
structure WienerAlgebra extends BoundedContinuousFunction ℝ ℂ where
  is_wiener : IsWiener toFun

/-- A function is stationary if it is continuously differentiable and its derivative
    vanishes at infinity. -/
def IsStationary (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ Tendsto (deriv f) atTop (𝓝 0) ∧ Tendsto (deriv f) atBot (𝓝 0)

/-- The Stationary Wiener Algebra, a subalgebra of the Wiener Algebra. -/
structure StationaryWienerAlgebra extends WienerAlgebra where
  is_stationary : IsStationary toFun
