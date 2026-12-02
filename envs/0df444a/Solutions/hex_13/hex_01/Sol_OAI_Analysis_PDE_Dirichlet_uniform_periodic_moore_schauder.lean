-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.uniform_periodic_moore_schauder
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:26:34.647174+00:00
-- url     : https://prove2.me/submissions/99b29f4d-4e40-4e25-ac03-1bf623e6ce04

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_aa.hex_e1.Def_OAIQ538LSB011

section
-- module Solutions.OAIQ538LS.Moore_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the signed determinant, its differential, and its cofactor,
including at singular matrices. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)

theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Continuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_HolderCompactness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Quantitative Hölder control gives equicontinuity with one modulus for the
whole family, as needed by the compactness step of the continuity method. -/
theorem equicontinuous_of_uniform_holder
    {E Y ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup Y]
    {u : ι → E → Y} {α C : ℝ} (hα : 0 < α)
    (hu : ∀ i x y, ‖u i x - u i y‖ ≤ C * (dist x y) ^ α) : Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨δ, hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx
  have hb : dist (u i x₀) (u i x) ≤ C * (dist x₀ x) ^ α := by
    simpa only [dist_eq_norm] using hu i x₀ x
  exact hb.trans_lt (hsmall hd)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)

theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffOn_two_of_derivative_fields {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → F} {G : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F}
    (hv : ∀ x ∈ Ω, HasFDerivAt v (G x) x)
    (hG : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hH : ContinuousOn H Ω) : ContDiffOn ℝ 2 v Ω := by
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hH.congr (fun x hx ↦ (hG x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv x hx).fderiv)⟩

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

/-- Membership in the complete graph space implies genuine C² regularity. -/
theorem contDiffOn_value (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α) :
    ContDiffOn ℝ 2 (boundedZeroExtension (C2Holder.value f)) Ω :=
  contDiffOn_two_of_derivative_fields hΩ
    (fun _ hx ↦ C2Holder.hasFDerivAt_value_extension f hx)
    (fun _ hx ↦ C2Holder.hasFDerivAt_first_extension f hx)
    ((continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F)
      (C2Holder.secondDerivative f)).mono hΩK)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderNorm
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

namespace C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedSpace
/-- Uniform bounds on the actual jet and the Hessian's Hölder differences
control the Banach norm, in particular for differences of approximating solutions. -/
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderEquationLimit
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

theorem quaternionHessianField_eq_of_secondDerivative_eq {n s : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    (g : C2Holder (F := ℝ) hΩK α) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : K)
    (h : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x = fderiv ℝ (fderiv ℝ f) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x = OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap slots (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  rw [h]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RadialIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact scaling of the integrable radial majorants used in the Schauder estimates. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rieszBallMass_nonneg (μ : Measure E) (α : ℝ) : 0 ≤ rieszBallMass μ α :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg y) _

theorem integrableOn_riesz_majorant (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα : 0 < α) (R : ℝ) :
    IntegrableOn (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (ball 0 R) μ := by
  apply integrableOn_ball_of_norm_le_rpow hd (C := 1)
    (α := (Module.finrank ℝ E : ℝ) - α) (by linarith)
  · filter_upwards with y
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
      neg_sub, one_mul]
    exact le_rfl
  · exact (by fun_prop : Measurable (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)))).aestronglyMeasurable

theorem integral_riesz_majorant_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ y in ball (0 : E) R, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ) =
      R ^ α * rieszBallMass μ α := by
  have he := μ.setIntegral_comp_smul_of_pos
    (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (ball (0 : E) 1) hR
  have himage : R • ball (0 : E) 1 = ball 0 R := by
    rw [_root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hf (y : E) : ‖R • y‖ ^ (α - (Module.finrank ℝ E : ℝ)) =
      R ^ (α - (Module.finrank ℝ E : ℝ)) * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg y)]
  simp only [himage, hf, integral_const_mul, smul_eq_mul] at he
  have hp : R ^ Module.finrank ℝ E * R ^ (α - (Module.finrank ℝ E : ℝ)) = R ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  have hh := congrArg (fun t : ℝ => R ^ Module.finrank ℝ E * t) he
  rw [← mul_assoc, hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
  exact hh.symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TailIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Integrability and exact scaling of the far-field radial majorant. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rieszTailMass_nonneg (μ : Measure E) (α : ℝ) : 0 ≤ rieszTailMass μ α :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg y) _

theorem integrableOn_riesz_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) {α R : ℝ} (hα : α < 1) (hR : 0 < R) :
    IntegrableOn (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
      {y : E | R < ‖y‖} μ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let g : ℝ → ℝ := (Ioi R).indicator (fun r => r ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hscalar : IntegrableOn
      (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * r ^ (α - (Module.finrank ℝ E : ℝ) - 1))
      (Ioi R) := by
    apply (integrableOn_Ioi_rpow_of_lt (show α - 2 < -1 by linarith) hR).congr_fun _ measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have hwhole := hscalar.integrable_indicator measurableSet_Ioi
  have heq (r : ℝ) : r ^ (Module.finrank ℝ E - 1) • g r =
      (Ioi R).indicator
        (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * r ^ (α - (Module.finrank ℝ E : ℝ) - 1)) r := by
    by_cases hr : R < r <;> simp [g, hr, smul_eq_mul]
  have hnorm : Integrable (fun y : E => g ‖y‖) μ := by
    apply (integrable_fun_norm_addHaar μ).mpr
    simpa only [heq, IntegrableOn] using! hwhole.restrict (s := Ioi (0 : ℝ))
  rw [← integrable_indicator_iff (measurableSet_lt measurable_const continuous_norm.measurable)]
  simpa [g, Set.indicator] using! hnorm

theorem integral_riesz_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ y in {y : E | R < ‖y‖}, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) ∂μ) =
      R ^ (α - 1) * rieszTailMass μ α := by
  have he := μ.setIntegral_comp_smul_of_pos
    (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) {y : E | 1 < ‖y‖} hR
  have himage : R • {y : E | 1 < ‖y‖} = {y : E | R < ‖y‖} := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    rw [← div_eq_inv_mul, lt_div_iff₀ hR, one_mul]
  have hf (y : E) : ‖R • y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) =
      R ^ (α - (Module.finrank ℝ E : ℝ) - 1) * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg y)]
  simp only [himage, hf, integral_const_mul, smul_eq_mul] at he
  have hp : R ^ Module.finrank ℝ E * R ^ (α - (Module.finrank ℝ E : ℝ) - 1) = R ^ (α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  have hh := congrArg (fun t : ℝ => R ^ Module.finrank ℝ E * t) he
  rw [← mul_assoc, hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
  exact hh.symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differential formulas for the radial powers underlying the Newtonian kernel.
All derivatives below are actual real Fréchet derivatives. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffAt_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (radialPower p) x :=
  (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

theorem hasFDerivAt_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPower p) (radialPowerGradient p x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  have hc : (p * (‖x‖ ^ 2) ^ (p - 1)) * 2 = 2 * p * (‖x‖ ^ 2) ^ (p - 1) := by ring
  simpa only [radialPower, radialPowerGradient, smul_smul, Nat.cast_ofNat, hc] using! h

theorem radialPowerHessian_apply (p : ℝ) (x v w : E) :
    radialPowerHessian p x v w =
      2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  simp [radialPowerHessian, smul_eq_mul, mul_assoc]

theorem hasFDerivAt_radialPowerGradient (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPowerGradient p) (radialPowerHessian p x) x := by
  have hp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p - 1) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  have h := (hp.const_mul (2 * p)).smul (realInnerBilinear (E := E)).hasFDerivAt
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext v w
  change 2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (⟪x, v⟫ * ⟪x, w⟫) =
    2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      (2 * p * (((p - 1) * (‖x‖ ^ 2) ^ (p - 1 - 1) * 2) * ⟪x, v⟫)) * ⟪x, w⟫
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

theorem fderiv_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (radialPower p) x = radialPowerGradient p x :=
  (hasFDerivAt_radialPower p hx).fderiv

theorem second_fderiv_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (radialPower p)) x = radialPowerHessian p x := by
  have hne : ∀ᶠ y in 𝓝 x, y ≠ (0 : E) := (isOpen_compl_singleton.mem_nhds hx)
  have he : fderiv ℝ (radialPower p) =ᶠ[𝓝 x] radialPowerGradient p :=
    hne.mono fun y hy => fderiv_radialPower p hy
  rw [he.fderiv_eq]
  exact (hasFDerivAt_radialPowerGradient p hx).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Newtonian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Harmonicity and size estimates for the actual Newtonian kernel away from its pole. -/

noncomputable section
open scoped RealInnerProductSpace Topology
open InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem radial_rpow_step (p : ℝ) {x : E} (hx : x ≠ 0) :
    (‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (p - 1) := by
  rw [← Real.rpow_add_one (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  congr 1
  ring

theorem radialPowerHessian_apply_bound (p : ℝ) (x v w : E) :
    ‖radialPowerHessian p x v w‖ ≤ (|2 * p * (‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖ := by
  let A := 2 * p * (‖x‖ ^ 2) ^ (p - 1)
  let B := 4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)
  rw [radialPowerHessian_apply, Real.norm_eq_abs]
  change |A * ⟪v, w⟫ + B * ⟪x, v⟫ * ⟪x, w⟫| ≤ (|A| + |B| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖
  calc
    _ ≤ |A * ⟪v, w⟫| + |B * ⟪x, v⟫ * ⟪x, w⟫| := abs_add_le _ _
    _ = |A| * |⟪v, w⟫| + |B| * |⟪x, v⟫| * |⟪x, w⟫| := by simp only [abs_mul]
    _ ≤ |A| * (‖v‖ * ‖w‖) + |B| * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      gcongr <;> exact abs_real_inner_le_norm _ _
    _ = _ := by ring

theorem radialPowerHessian_norm_le_raw (p : ℝ) (x : E) :
    ‖radialPowerHessian p x‖ ≤ |2 * p * (‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2 := by
  apply (radialPowerHessian p x).opNorm_le_bound (by positivity)
  intro v
  apply (radialPowerHessian p x v).opNorm_le_bound (by positivity)
  intro w
  exact radialPowerHessian_apply_bound p x v w

theorem radialPowerHessian_norm_le (p : ℝ) {x : E} (hx : x ≠ 0) :
    ‖radialPowerHessian p x‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
  have h := radialPowerHessian_norm_le_raw p x
  rw [abs_mul (2 * p), abs_mul (4 * p * (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg ‖x‖) (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg ‖x‖) (p - 2)),
    mul_assoc _ ((‖x‖ ^ 2) ^ (p - 2)), radial_rpow_step p hx, ← add_mul] at h
  exact h

theorem laplacian_radialPower [FiniteDimensional ℝ E] (p : ℝ) {x : E} (hx : x ≠ 0) :
    (laplacian (radialPower p : E → ℝ) : E → ℝ) x =
      2 * p * ((Module.finrank ℝ E : ℝ) + 2 * (p - 1)) * (‖x‖ ^ 2) ^ (p - 1) := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (radialPower p) b]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      iteratedFDeriv ℝ 2 (radialPower p) x ![b i, b i] =
        2 * p * (‖x‖ ^ 2) ^ (p - 1) +
        (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)) * ⟪x, b i⟫ ^ 2 := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    change (fderiv ℝ (fderiv ℝ (radialPower p)) x) (b i) (b i) = _
    rw [second_fderiv_radialPower p hx]
    rw [radialPowerHessian_apply, b.inner_eq_one]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  rw [mul_assoc _ ((‖x‖ ^ 2) ^ (p - 2)), radial_rpow_step p hx]
  ring

omit [InnerProductSpace ℝ E] in
theorem newtonianKernel_eq_norm_rpow (m : ℕ) (x : E) :
    newtonianKernel m x = ‖x‖ ^ (2 - (m : ℝ)) := by
  unfold newtonianKernel radialPower
  rw [← Real.rpow_natCast_mul (norm_nonneg x)]
  congr 1
  push_cast
  ring

theorem laplacian_newtonianKernel [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    (laplacian (newtonianKernel (Module.finrank ℝ E) : E → ℝ) : E → ℝ) x = 0 := by
  change (laplacian (radialPower (1 - (Module.finrank ℝ E : ℝ) / 2) : E → ℝ) : E → ℝ) x = 0
  rw [laplacian_radialPower _ hx]
  have he : (Module.finrank ℝ E : ℝ) + 2 * (1 - (Module.finrank ℝ E : ℝ) / 2 - 1) = 0 := by ring
  rw [he, mul_zero, zero_mul]

theorem newtonianKernel_second_fderiv_norm_le (m : ℕ) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (newtonianKernel m)) x‖ ≤
      (|2 - (m : ℝ)| + |(m : ℝ) * ((m : ℝ) - 2)|) * ‖x‖ ^ (-(m : ℝ)) := by
  change ‖fderiv ℝ (fderiv ℝ (radialPower (1 - (m : ℝ) / 2))) x‖ ≤ _
  rw [second_fderiv_radialPower _ hx]
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) =
      (m : ℝ) * ((m : ℝ) - 2) := by ring
  have hp : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  simpa only [hc1, hc2, hp] using radialPowerHessian_norm_le (1 - (m : ℝ) / 2) hx

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Singular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Hölder cancellation that makes the Newtonian second-derivative kernel integrable. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem newtonianSizeConstant_nonneg (m : ℕ) : 0 ≤ newtonianSizeConstant m :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newtonianEntry_bound (m : ℕ) {y : E} (hy : y ≠ 0) (v w : E) :
    |newtonianSecond m y v w| ≤ newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖newtonianSecond m y v‖ * ‖w‖ := (newtonianSecond m y v).le_opNorm w
    _ ≤ (‖newtonianSecond m y‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right ((newtonianSecond m y).le_opNorm v) (norm_nonneg w)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (newtonianKernel_second_fderiv_norm_le m hy) (norm_nonneg v))
      (norm_nonneg w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compensatedNewtonianEntry_bound (f : E → ℝ) (x v w : E) {H α : ℝ}
    (hH : 0 ≤ H) (hf : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    {y : E} (hy : y ≠ 0) :
    ‖compensatedNewtonianEntry f x v w y‖ ≤ H * newtonianSizeConstant (Module.finrank ℝ E) * ‖v‖ * ‖w‖ *
      ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) := by
  have hK := newtonianEntry_bound (Module.finrank ℝ E) hy v w
  rw [compensatedNewtonianEntry, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (H * ‖y‖ ^ α) *
        (newtonianSizeConstant (Module.finrank ℝ E) * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ‖v‖ * ‖w‖) :=
      mul_le_mul (hf y) hK (abs_nonneg _) (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by
      rw [show α - (Module.finrank ℝ E : ℝ) = α + -(Module.finrank ℝ E : ℝ) by ring,
        Real.rpow_add (norm_pos_iff.mpr hy)]
      ring

omit [FiniteDimensional ℝ E] in
theorem measurable_newtonianSecond (m : ℕ) : Measurable (newtonianSecond (E := E) m) :=
  measurable_fderiv ℝ _

theorem measurable_compensatedNewtonianEntry (f : E → ℝ) (hf : Measurable f) (x v w : E) :
    Measurable (compensatedNewtonianEntry f x v w) :=
  ((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
    ((ContinuousLinearMap.measurable_apply w).comp
      ((ContinuousLinearMap.measurable_apply v).comp (measurable_newtonianSecond _)))

/-- This statement supplies the genuine Bochner integrability needed before differentiating a
Newtonian potential. The only regularity premise on the data is its stated Hölder increment bound. -/
theorem locallyIntegrable_compensatedNewtonianEntry (f : E → ℝ) (x v w : E)
    (hd : 1 ≤ Module.finrank ℝ E) (hf : Measurable f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrable (compensatedNewtonianEntry f x v w) μ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  apply locallyIntegrable_of_norm_le_rpow hd
    (α := (Module.finrank ℝ E : ℝ) - α)
    (C := H * newtonianSizeConstant (Module.finrank ℝ E) * ‖v‖ * ‖w‖) (by linarith)
  · have hzero : ∀ᵐ y ∂μ, y ≠ (0 : E) := by rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simpa only [neg_sub] using compensatedNewtonianEntry_bound f x v w hH hholder hy
  · exact (measurable_compensatedNewtonianEntry f hf x v w).aestronglyMeasurable

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_KernelScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Homogeneity and smoothness of the actual Newtonian Hessian entries. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffAt_newtonianEntry (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (newtonianEntry m v w) x := by
  have h : ContDiffAt ℝ ⊤ (newtonianKernel m : E → ℝ) x :=
    contDiffAt_radialPower _ hx
  have h1 : ContDiffAt ℝ ⊤ (fderiv ℝ (newtonianKernel m : E → ℝ)) x :=
    h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (newtonianKernel m : E → ℝ))) x :=
    h1.fderiv_right (by norm_num)
  exact (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem newtonianEntry_formula (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0) :
    newtonianEntry m v w x =
      (2 - (m : ℝ)) * ‖x‖ ^ (-(m : ℝ)) * ⟪v, w⟫ +
      (m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (-(m : ℝ) - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  change (fderiv ℝ (fderiv ℝ (radialPower (1 - (m : ℝ) / 2))) x) v w = _
  rw [second_fderiv_radialPower _ hx, radialPowerHessian_apply]
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) =
      (m : ℝ) * ((m : ℝ) - 2) := by ring
  have hp1 : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  have hp2 : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 2) = ‖x‖ ^ (-(m : ℝ) - 2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  rw [hc1, hc2, hp1, hp2]

theorem newtonianEntry_smul (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    newtonianEntry m v w (c • x) = c ^ (-(m : ℝ)) * newtonianEntry m v w x := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  rw [newtonianEntry_formula m v w hcx, newtonianEntry_formula m v w hx,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  simp only [Real.mul_rpow hc.le (norm_nonneg x), real_inner_smul_left]
  have hp : c ^ (-(m : ℝ) - 2) * c ^ 2 = c ^ (-(m : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hc]
    congr 1
    ring
  calc
    _ = c ^ (-(m : ℝ)) * ((2 - (m : ℝ)) * ‖x‖ ^ (-(m : ℝ)) * ⟪v, w⟫) +
        (c ^ (-(m : ℝ) - 2) * c ^ 2) *
          ((m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (-(m : ℝ) - 2) * ⟪x, v⟫ * ⟪x, w⟫) := by ring
    _ = _ := by rw [hp]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_KernelDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Decay of the derivative of the actual Newtonian Hessian kernel. -/

noncomputable section
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_smul_of_eventual_scaling (f : E → ℝ) (c a : ℝ) (x : E)
    (hc : c ≠ 0) (hf : DifferentiableAt ℝ f x)
    (hfc : DifferentiableAt ℝ f (c • x))
    (hh : ∀ᶠ y in 𝓝 x, f (c • y) = a * f y) :
    fderiv ℝ f (c • x) = (a / c) • fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun y => f (c • y)) (a • fderiv ℝ f x) x :=
    (hf.hasFDerivAt.const_mul a).congr_of_eventuallyEq hh
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] ℝ => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hev
  change (fderiv ℝ f (c • x)) v = (a / c) * (fderiv ℝ f x) v
  apply (mul_left_cancel₀ hc)
  calc
    c * (fderiv ℝ f (c • x)) v = a * (fderiv ℝ f x) v := hev
    _ = c * ((a / c) * (fderiv ℝ f x) v) := by field_simp

theorem fderiv_newtonianEntry_smul (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    fderiv ℝ (newtonianEntry m v w) (c • x) =
      c ^ (-(m : ℝ) - 1) • fderiv ℝ (newtonianEntry m v w) x := by
  have hh : ∀ᶠ y in 𝓝 x,
      newtonianEntry m v w (c • y) = c ^ (-(m : ℝ)) * newtonianEntry m v w y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact newtonianEntry_smul m v w hy hc
  have h := fderiv_smul_of_eventual_scaling (newtonianEntry m v w) c (c ^ (-(m : ℝ))) x
    hc.ne' ((contDiffAt_newtonianEntry m v w hx).differentiableAt (by norm_num))
    ((contDiffAt_newtonianEntry m v w (smul_ne_zero hc.ne' hx)).differentiableAt (by norm_num)) hh
  rwa [← Real.rpow_sub_one hc.ne'] at h

theorem newtonianEntry_fderiv_decay [FiniteDimensional ℝ E] (m : ℕ) (v w : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ (newtonianEntry m v w) x‖ ≤ C * ‖x‖ ^ (-(m : ℝ) - 1) := by
  have hc : ContinuousOn (fun x => ‖fderiv ℝ (newtonianEntry m v w) x‖)
      (Metric.sphere (0 : E) 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by intro he; simp [he] at hx
    exact ((contDiffAt_newtonianEntry m v w hx0).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let q := ‖x‖⁻¹ • x
  have hq : q ∈ Metric.sphere (0 : E) 1 := by
    simp [q, norm_smul, hn.ne']
  have hq0 : q ≠ 0 := by intro he; simp [he] at hq
  have hs := fderiv_newtonianEntry_smul m v w hq0 hn
  have he : ‖x‖ • q = x := smul_inv_smul₀ hn.ne' x
  rw [he] at hs
  have hb : ‖fderiv ℝ (newtonianEntry m v w) q‖ ≤ |B| + 1 := by
    have hb' := hB q hq
    simp only [Real.norm_eq_abs, abs_norm] at hb'
    exact hb'.trans (by linarith [le_abs_self B])
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg hn.le (-(m : ℝ) - 1))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RadialMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Radial second moments and the symmetry behind Newtonian kernel cancellation. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem radialMoment_offDiagonal {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) (hij : i ≠ j) :
    radialMoment ρ i j = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, hij.symm]
  have he := MeasureTheory.integral_comp e
    (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * y i * y j)
  simp only [e.norm_map, hei, hej] at he
  have hf : (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * -y i * y j) =
      fun y => -(ρ ‖y‖ * y i * y j) := by funext y; ring
  rw [hf, integral_neg] at he
  dsimp [radialMoment]
  linarith

theorem radialMoment_diagonal_eq {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) :
    radialMoment ρ i i = radialMoment ρ j j := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have he := MeasureTheory.integral_comp e
    (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * y i * y i)
  simp only [e.norm_map, hei] at he
  exact he.symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Cancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact cancellation of the actual Newtonian Hessian on concentric annuli. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem newtonianEntry_coordinate {m : ℕ} (i j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ≠ 0) :
    newtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y =
      (2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j := by
  rw [newtonianEntry_formula m _ _ hy]
  by_cases hij : i = j
  · subst j
    simp [EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_right, hij, Ne.symm hij]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_NearField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative near-field estimate for the Newtonian Hessian singular integral. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrableOn_compensatedNewtonianEntry (f : E → ℝ) (x v w : E)
    (hd : 1 ≤ Module.finrank ℝ E) (hf : Measurable f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) :
    IntegrableOn (compensatedNewtonianEntry f x v w) (ball 0 R) μ :=
  ((locallyIntegrable_compensatedNewtonianEntry f x v w hd hf hH hα hholder μ).integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Potential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Newtonian convolution and its classical derivatives for smooth compact data. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem locallyIntegrable_newtonianKernel {m : ℕ} (hm : 1 ≤ m) :
    LocallyIntegrable (newtonianKernel (E := EuclideanSpace ℝ (Fin m)) m) := by
  apply locallyIntegrable_of_norm_le_rpow (by simpa using hm)
    (α := (m : ℝ) - 2) (C := 1) (by simp only [finrank_euclideanSpace_fin] <;> linarith)
  · filter_upwards [] with y
    rw [newtonianKernel_eq_norm_rpow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul]
    simp only [neg_sub]
    exact le_rfl
  · have he : newtonianKernel (E := EuclideanSpace ℝ (Fin m)) m =
        fun y => ‖y‖ ^ (2 - (m : ℝ)) := funext (newtonianKernel_eq_norm_rpow m)
    rw [he]
    exact (measurable_norm.pow_const _).aestronglyMeasurable

theorem newtonianPotential_eq_convolution {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    newtonianPotential f =
      newtonianKernel m ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := rfl

theorem newtonianPotential_integrable {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => newtonianKernel m y * f (x - y)) :=
  hfc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf x

theorem contDiff_newtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hfc : HasCompactSupport f) : ContDiff ℝ k (newtonianPotential f) := by
  rw [newtonianPotential_eq_convolution]
  exact hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf

theorem hasFDerivAt_newtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (newtonianPotential f)
      ((newtonianKernel m ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR
        (EuclideanSpace ℝ (Fin m)), volume] fderiv ℝ f) x) x := by
  rw [newtonianPotential_eq_convolution]
  exact hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PotentialDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiation of the Newtonian convolution on the compact smooth data. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem fderiv_newtonianPotential_apply {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (newtonianPotential f) x v = newtonianPotential (fun y => fderiv ℝ f y v) x := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    (locallyIntegrable_newtonianKernel hm) (hf.continuous_fderiv one_ne_zero) x
  rw [(hasFDerivAt_newtonianPotential hm f hf hfc x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (newtonianKernel m y) (fderiv ℝ f (x - y))) v = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp

theorem second_fderiv_newtonianPotential_apply {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w =
      newtonianPotential (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hU : ContDiff ℝ 2 (newtonianPotential f) := contDiff_newtonianPotential hm f hf hfc
  have hDU : ContDiff ℝ 1 (fderiv ℝ (newtonianPotential f)) := hU.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (newtonianPotential f) y w) =
      newtonianPotential (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_newtonianPotential_apply hm f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_newtonianPotential_apply hm _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Regularized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth regularizations of the Newtonian kernel and their actual Hessians. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ⊤ (shiftedRadialPower (E := E) p s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).rpow_const_of_ne
    (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖)))

theorem hasFDerivAt_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (shiftedRadialPower p s) (shiftedRadialGradient p s x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add s).rpow_const
    (p := p) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖))))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  have hc : (p * (s + ‖x‖ ^ 2) ^ (p - 1)) * 2 = 2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) := by ring
  simpa only [shiftedRadialPower, shiftedRadialGradient, smul_smul, Nat.cast_ofNat, hc] using! h

theorem shiftedRadialHessian_apply (p s : ℝ) (x v w : E) :
    shiftedRadialHessian p s x v w =
      2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  simp [shiftedRadialHessian, smul_eq_mul, mul_assoc]

theorem hasFDerivAt_shiftedRadialGradient (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (shiftedRadialGradient p s) (shiftedRadialHessian p s x) x := by
  have hp := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add s).rpow_const
    (p := p - 1) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖))))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  have h := (hp.const_mul (2 * p)).smul (realInnerBilinear (E := E)).hasFDerivAt
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext v w
  change 2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * (⟪x, v⟫ * ⟪x, w⟫) =
    2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      (2 * p * (((p - 1) * (s + ‖x‖ ^ 2) ^ (p - 1 - 1) * 2) * ⟪x, v⟫)) * ⟪x, w⟫
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

theorem fderiv_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    fderiv ℝ (shiftedRadialPower p s) x = shiftedRadialGradient p s x :=
  (hasFDerivAt_shiftedRadialPower p hs x).fderiv

theorem second_fderiv_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    fderiv ℝ (fderiv ℝ (shiftedRadialPower p s)) x = shiftedRadialHessian p s x := by
  have he : fderiv ℝ (shiftedRadialPower (E := E) p s) = shiftedRadialGradient p s :=
    funext (fderiv_shiftedRadialPower p hs)
  rw [he]
  exact (hasFDerivAt_shiftedRadialGradient p hs x).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RegularizedBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform singular majorants for the smooth Newtonian regularizations. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shiftedRadialHessian_apply_bound (p s : ℝ) (x v w : E) :
    ‖shiftedRadialHessian p s x v w‖ ≤ (|2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖ := by
  rw [shiftedRadialHessian_apply, Real.norm_eq_abs]
  calc
    _ ≤ |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫| +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫| := abs_add_le _ _
    _ = |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| * |⟪v, w⟫| +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * |⟪x, v⟫| * |⟪x, w⟫| := by
      simp only [abs_mul]
    _ ≤ |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| * (‖v‖ * ‖w‖) +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      gcongr <;> exact abs_real_inner_le_norm _ _
    _ = _ := by ring

theorem shiftedRadialHessian_apply_le_singular {p s : ℝ} (hp : p ≤ 1) (hs : 0 ≤ s)
    {x : E} (hx : x ≠ 0) (v w : E) :
    ‖shiftedRadialHessian p s x v w‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) * ‖v‖ * ‖w‖ := by
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsx : 0 < s + ‖x‖ ^ 2 := add_pos_of_nonneg_of_pos hs hx2
  have hrad : (s + ‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 ≤ (s + ‖x‖ ^ 2) ^ (p - 1) := by
    calc
      _ ≤ (s + ‖x‖ ^ 2) ^ (p - 2) * (s + ‖x‖ ^ 2) := by gcongr; linarith
      _ = _ := by rw [← Real.rpow_add_one hsx.ne']; congr 1; ring
  have hpow : (s + ‖x‖ ^ 2) ^ (p - 1) ≤ (‖x‖ ^ 2) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)
  have hc : |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2 ≤
        (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
    rw [abs_mul (2 * p), abs_mul (4 * p * (p - 1)),
      abs_of_nonneg (Real.rpow_nonneg hsx.le _), abs_of_nonneg (Real.rpow_nonneg hsx.le _)]
    have h1 := mul_le_mul_of_nonneg_left hrad (abs_nonneg (4 * p * (p - 1)))
    have h2 := mul_le_mul_of_nonneg_left hpow (add_nonneg (abs_nonneg (2 * p)) (abs_nonneg (4 * p * (p - 1))))
    nlinarith
  exact (shiftedRadialHessian_apply_bound p s x v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg v)) (norm_nonneg w))

theorem shiftedNewtonianHessian_bound (m : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ≠ 0) (v w : E) :
    ‖shiftedRadialHessian (1 - (m : ℝ) / 2) s x v w‖ ≤
      newtonianSizeConstant m * ‖x‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by
  have h := shiftedRadialHessian_apply_le_singular (p := 1 - (m : ℝ) / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hs hx v w
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) = (m : ℝ) * (m - 2) := by ring
  have hp : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    norm_num
    ring
  simpa only [hc1, hc2, hp, newtonianSizeConstant] using h

theorem tendsto_shiftedRadialHessian (p : ℝ) {x : E} (hx : x ≠ 0) (v w : E) :
    Filter.Tendsto (fun s : ℝ => shiftedRadialHessian p s x v w) (𝓝 0)
      (𝓝 (radialPowerHessian p x v w)) := by
  have hbase : ContinuousAt (fun s : ℝ => s + ‖x‖ ^ 2) 0 := by fun_prop
  have hne : (0 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 := hbase.rpow_const (p := p - 1) (Or.inl hne)
  have h2 := hbase.rpow_const (p := p - 2) (Or.inl hne)
  have ht : ContinuousAt (fun s : ℝ =>
      2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫) 0 :=
    ((continuousAt_const.mul h1).mul continuousAt_const).add
      (((continuousAt_const.mul h2).mul continuousAt_const).mul continuousAt_const)
  simpa only [shiftedRadialHessian_apply, radialPowerHessian_apply, zero_add] using ht.tendsto

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PolarBall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Polar integration on a Euclidean ball, with its exact volume normalization. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem integral_ball_radial {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) (R : ℝ) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, g ‖y‖) =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        ∫ t in Ioo (0 : ℝ) R, t ^ (m - 1) * g t := by
  let E := EuclideanSpace ℝ (Fin m)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m))
    simpa using (show 0 < m by omega))
  have he := integral_fun_norm_addHaar (volume : Measure E) ((Iio R).indicator g)
  have hspace : (fun y : E => (Iio R).indicator g ‖y‖) = (ball (0 : E) R).indicator (fun y => g ‖y‖) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [hy]
  have hscalar (t : ℝ) : t ^ (m - 1) • (Iio R).indicator g t =
      (Iio R).indicator (fun t => t ^ (m - 1) * g t) t := by
    by_cases ht : t < R <;> simp [ht, smul_eq_mul]
  rw [hspace, integral_indicator measurableSet_ball] at he
  simp only [E, finrank_euclideanSpace_fin, hscalar, nsmul_eq_mul, smul_eq_mul] at he
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio] at he
  simpa only [mul_assoc] using he

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RadialFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact one-dimensional flux integral for a smooth radial power. -/

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

theorem hasDerivAt_radialFlux {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (radialFlux m p s) (t ^ (m - 1) * radialTrace m p s t) t := by
  have hb := (((hasDerivAt_id t).pow 2).const_add s).rpow_const
    (p := p - 1) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg t))))
  have h := (((hasDerivAt_id t).pow m).mul hb).const_mul (2 * p)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp [radialFlux]
    ring
  · have ht : t ^ m = t ^ (m - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    dsimp [radialTrace]
    rw [ht, show p - 1 - 1 = p - 2 by ring]
    ring

theorem continuous_radialTrace (m : ℕ) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (radialTrace m p s) := by
  have hb : Continuous (fun t : ℝ => s + t ^ 2) := by fun_prop
  have hn (t : ℝ) : s + t ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg t))
  have h1 : Continuous (fun t : ℝ => (s + t ^ 2) ^ (p - 1)) := hb.rpow_const (fun t => Or.inl (hn t))
  have h2 : Continuous (fun t : ℝ => (s + t ^ 2) ^ (p - 2)) := hb.rpow_const (fun t => Or.inl (hn t))
  exact ((continuous_const.mul h1).add ((continuous_const.mul h2).mul (continuous_id.pow 2)))

theorem integral_radialTrace {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    (∫ t in Ioo (0 : ℝ) R, t ^ (m - 1) * radialTrace m p s t) =
      2 * p * R ^ m * (s + R ^ 2) ^ (p - 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (m - 1) * radialTrace m p s t) volume 0 R :=
    ((continuous_id.pow _).mul (continuous_radialTrace m p hs)).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_radialFlux hm p hs t) hi
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo] at he
  simpa [radialFlux, show m ≠ 0 by omega] using he

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_BallMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Radial quadratic moments on a ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ}

theorem ballWeight_integral (ρ : ℝ → ℝ) (R : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ y, ballWeight ρ R ‖y‖ * f y) = ∫ y in ball 0 R, ρ ‖y‖ * f y := by
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext y
  by_cases hy : ‖y‖ < R <;> simp [ballWeight, hy]

theorem ballMoment_offDiagonal (ρ : ℝ → ℝ) (R : ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) i * y j) = 0 := by
  have h := radialMoment_offDiagonal (ballWeight ρ R) i j hij
  simpa only [radialMoment, mul_assoc, ballWeight_integral] using h

theorem ballMoment_diagonal_eq (ρ : ℝ → ℝ) (R : ℝ) (i j : Fin m) :
    (∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) i * y i) =
      ∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) j * y j := by
  have h := radialMoment_diagonal_eq (ballWeight ρ R) i j
  simpa only [radialMoment, mul_assoc, ballWeight_integral] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RegularizedMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact Hessian mass of a smooth radial regularization on a ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped RealInnerProductSpace BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem continuous_shiftedRadialHessian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) {s : ℝ} (hs : 0 < s) (v w : E) :
    Continuous (fun x => shiftedRadialHessian p s x v w) := by
  have h1 := (contDiff_shiftedRadialPower (E := E) (p - 1) hs).continuous
  have h2 := (contDiff_shiftedRadialPower (E := E) (p - 2) hs).continuous
  have he : (fun x => shiftedRadialHessian p s x v w) = fun x =>
      2 * p * shiftedRadialPower (p - 1) s x * ⟪v, w⟫ +
      4 * p * (p - 1) * shiftedRadialPower (p - 2) s x * ⟪x, v⟫ * ⟪x, w⟫ := by
    funext x
    exact shiftedRadialHessian_apply p s x v w
  rw [he]
  exact ((continuous_const.mul h1).mul continuous_const).add
    (((continuous_const.mul h2).mul (continuous_id.inner continuous_const)).mul
      (continuous_id.inner continuous_const))

theorem integrableOn_continuous_ball {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (R : ℝ) : IntegrableOn f (ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

theorem shiftedRadialHessian_coordinate {m : ℕ} (p s : ℝ) (i j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) :
    shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      2 * p * (s + ‖y‖ ^ 2) ^ (p - 1) * (if i = j then 1 else 0) +
      4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y j := by
  rw [shiftedRadialHessian_apply]
  by_cases hij : i = j
  · subst j
    simp [EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_right, hij, Ne.symm hij]

theorem shiftedRadialHessian_ball_diag_eq {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (i j : Fin m) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) =
    ∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) := by
  have hA := integrableOn_continuous_ball
    (fun y : EuclideanSpace ℝ (Fin m) => 2 * p * (s + ‖y‖ ^ 2) ^ (p - 1))
    ((contDiff_shiftedRadialPower (p - 1) hs).continuous.const_mul _) R
  have hB (i : Fin m) := integrableOn_continuous_ball
    (fun y : EuclideanSpace ℝ (Fin m) => 4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y i)
    ((((contDiff_shiftedRadialPower (p - 2) hs).continuous.const_mul _).mul
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i)).mul
        (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i)) R
  simp_rw [shiftedRadialHessian_coordinate, ite_true, mul_one]
  rw [integral_add hA (hB i), integral_add hA (hB j)]
  congr 1
  exact ballMoment_diagonal_eq (fun t => 4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2)) R i j

theorem shiftedRadialHessian_ball_offDiagonal {m : ℕ} (p s R : ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  simp_rw [shiftedRadialHessian_coordinate, ite_eq_right hij, mul_zero, zero_add]
  exact ballMoment_offDiagonal (fun t => 4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2)) R i j hij

theorem shiftedRadialHessian_trace {m : ℕ} (p s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) = radialTrace m p s ‖y‖ := by
  simp_rw [shiftedRadialHessian_coordinate, ite_true, mul_one]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (∑ i : Fin m, 4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y i) =
      4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  dsimp [radialTrace]
  ring

theorem shiftedRadialHessian_ball_mass {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s R : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) (i : Fin m) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * p * R ^ m * (s + R ^ 2) ^ (p - 1)) := by
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega))
  calc
    _ = ∑ j : Fin m, ∫ y in ball 0 R, shiftedRadialHessian p s y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      simp_rw [shiftedRadialHessian_ball_diag_eq p hs R _ i]
      simp
    _ = ∫ y in ball 0 R, ∑ j : Fin m, shiftedRadialHessian p s y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
        integrableOn_continuous_ball _ (continuous_shiftedRadialHessian_apply p hs _ _) R).symm
    _ = ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, radialTrace m p s ‖y‖ := by
      simp only [shiftedRadialHessian_trace]
    _ = _ := by rw [integral_ball_radial hm, integral_radialTrace hm p hs hR]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Green
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Twice integrating smooth kernels against compactly supported data by parts. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder

theorem integral_mul_fderiv_compact {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f y v) = -∫ y, fderiv ℝ K y v * f y := by
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDK.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    ((hK.continuous.mul hDf).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_left)
    ((hK.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ => hK.differentiable one_ne_zero y) (fun y _ => hf.differentiable one_ne_zero y)

theorem integral_mul_second_fderiv_compact {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 2 K) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ (fderiv ℝ f) y v w) =
      ∫ y, fderiv ℝ (fderiv ℝ K) y w v * f y := by
  have hDK : ContDiff ℝ 1 (fderiv ℝ K) := hK.fderiv_right (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hKv : ContDiff ℝ 1 (fun y => fderiv ℝ K y v) := hDK.clm_apply contDiff_const
  have hfw : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  calc
    _ = ∫ y, K y * fderiv ℝ (fun z => fderiv ℝ f z w) y v := by
      congr 1
      funext y
      rw [fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)]
    _ = -∫ y, fderiv ℝ K y v * fderiv ℝ f y w :=
      integral_mul_fderiv_compact K _ (hK.of_le (by norm_num)) hfw (hfc.fderiv_apply ℝ w) v
    _ = ∫ y, fderiv ℝ (fun z => fderiv ℝ K z v) y w * f y := by
      rw [integral_mul_fderiv_compact _ f hKv (hf.of_le (by norm_num)) hfc w, neg_neg]
    _ = _ := by
      congr 1
      funext y
      rw [fderiv_apply_const _ y v w (hDK.differentiable one_ne_zero y)]

theorem shiftedRadialHessian_green {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialPower p s y * fderiv ℝ (fderiv ℝ f) y v w) =
      ∫ y, shiftedRadialHessian p s y v w * f y := by
  rw [integral_mul_second_fderiv_compact _ f
    ((contDiff_shiftedRadialPower p hs).of_le (by norm_num)) hf hfc v w]
  congr 1
  funext y
  rw [second_fderiv_shiftedRadialPower p hs y]
  congr 1
  simp only [shiftedRadialHessian_apply, real_inner_comm w v]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Reflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Translation and reflection identities for actual Fréchet derivatives. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

theorem fderiv_reflect_translate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : Differentiable ℝ f) (x y : E) :
    fderiv ℝ (fun z => f (x - z)) y = -fderiv ℝ f (x - y) := by
  have hg : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using! (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  simpa using! ((hf (x - y)).hasFDerivAt.comp y hg).fderiv

theorem second_fderiv_reflect_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x y v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (x - z))) y v w =
      fderiv ℝ (fderiv ℝ f) (x - y) v w := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (fun z => f (x - z)) = fun z => -fderiv ℝ f (x - z) := by
    funext z
    exact fderiv_reflect_translate f (hf.differentiable (by norm_num)) x z
  rw [he]
  change (fderiv ℝ (-(fun z => fderiv ℝ f (x - z))) y) v w = _
  rw [fderiv_neg, fderiv_reflect_translate (fderiv ℝ f) (hDf.differentiable one_ne_zero) x y, neg_neg]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth even radial cutoffs for the sharp near/far Schauder decomposition. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radialCutoff_neg (r : ℝ) (y : E) : radialCutoff r (-y) = radialCutoff r y := by
  simp [radialCutoff]

theorem radialCutoff_one {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) : radialCutoff r y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have he : ‖r⁻¹ • y‖ = ‖y‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    ring
  rw [he]
  have hq : ‖y‖ / r ≤ 1 := (div_le_one hr).mpr hy
  have hq0 : 0 ≤ ‖y‖ / r := div_nonneg (norm_nonneg _) hr.le
  nlinarith

theorem radialCutoff_unit_rescale (r : ℝ) (y : E) : radialCutoff r y = radialCutoff 1 (r⁻¹ • y) := by
  simp [radialCutoff]

theorem radialCutoff_fderiv_zero_outside {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r < ‖y‖) :
    fderiv ℝ (radialCutoff (E := E) r) y = 0 := by
  have he : radialCutoff (E := E) r =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hy)] with z hz
    exact radialCutoff_zero hr hz.le
  rw [he.fderiv_eq]
  simp

theorem radialCutoff_fderiv_scale {r : ℝ} (y : E) :
    fderiv ℝ (radialCutoff (E := E) r) y =
      (fderiv ℝ (radialCutoff (E := E) 1) (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E) := by
  have hlin : HasFDerivAt (fun z : E => r⁻¹ • z) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_smul _
  have h := ((contDiff_radialCutoff (E := E) 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (r⁻¹ • y)).hasFDerivAt.comp y hlin
  have he : radialCutoff (E := E) r = (radialCutoff (E := E) 1) ∘ (fun z : E => r⁻¹ • z) :=
    funext (radialCutoff_unit_rescale r)
  rw [he]
  exact h.fderiv

theorem radialCutoff_fderiv_bound [FiniteDimensional ℝ E] :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / r := by
  obtain ⟨C, hC⟩ := ((hasCompactSupport_radialCutoff (E := E) zero_lt_one).fderiv ℝ).exists_bound_of_continuous
    ((contDiff_radialCutoff 1).continuous_fderiv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro r hr y
  rw [radialCutoff_fderiv_scale]
  calc
    _ ≤ ‖fderiv ℝ (radialCutoff 1) (r⁻¹ • y)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (max C 0 + 1) * (r⁻¹ * 1) := by
      apply mul_le_mul (le_trans (hC _) (by linarith [le_max_left C 0]))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)
      · positivity
      · positivity
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Truncation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Globally smooth, even far-field Newtonian kernels and their odd derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newtonianEntry_neg (m : ℕ) (v w y : E) : newtonianEntry m v w (-y) = newtonianEntry m v w y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [newtonianEntry_formula m v w (neg_ne_zero.mpr hy), newtonianEntry_formula m v w hy]
    simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ ≤ r) : truncatedNewtonianEntry m v w r y = 0 := by
  simp [truncatedNewtonianEntry, radialCutoff_one hr hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_eventually_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ < r) : truncatedNewtonianEntry m v w r =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
  exact truncatedNewtonianEntry_zero m v w hr hz.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_truncatedNewtonianEntry (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (truncatedNewtonianEntry m v w r) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    exact contDiffAt_const.congr_of_eventuallyEq
      (truncatedNewtonianEntry_eventually_zero m v w hr (by simpa using hr))
  · exact (contDiffAt_const.sub (contDiff_radialCutoff r).contDiffAt).mul
      ((contDiffAt_newtonianEntry m v w hy).of_le le_top)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_neg (m : ℕ) (v w y : E) (r : ℝ) :
    truncatedNewtonianEntry m v w r (-y) = truncatedNewtonianEntry m v w r y := by
  simp only [truncatedNewtonianEntry, radialCutoff_neg, newtonianEntry_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_neg (m : ℕ) (v w y : E) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (truncatedNewtonianEntry m v w r) (-y) =
      -fderiv ℝ (truncatedNewtonianEntry m v w r) y := by
  have hdiff := (contDiff_truncatedNewtonianEntry m v w hr).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have h := fderiv_reflect_translate (truncatedNewtonianEntry m v w r) hdiff 0 y
  have he : (fun z : E => truncatedNewtonianEntry m v w r (0 - z)) = truncatedNewtonianEntry m v w r := by
    funext z
    simp only [zero_sub, truncatedNewtonianEntry_neg]
  rw [he, zero_sub] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ < r) : fderiv ℝ (truncatedNewtonianEntry m v w r) y = 0 := by
  rw [(truncatedNewtonianEntry_eventually_zero m v w hr hy).fderiv_eq]
  simp

theorem truncatedNewtonianEntry_fderiv_integral_zero (m : ℕ) (v w u : E) {r : ℝ} (hr : 0 < r)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    (∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u ∂μ) = 0 := by
  have h := integral_neg_eq_self (fun y : E => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) μ
  simp only [truncatedNewtonianEntry_fderiv_neg m v w _ hr, neg_apply, integral_neg] at h
  linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TruncationBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Scale-uniform first derivative estimates for the far-field kernel. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem radialCutoff_fderiv_weighted_bound :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 → ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / ‖y‖ := by
  obtain ⟨C, hC, hbound⟩ := radialCutoff_fderiv_bound (E := E)
  refine ⟨2 * C, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hh : ‖y‖ ≤ 2 * r
  · exact (hbound r hr y).trans ((div_le_div_iff₀ hr hn).mpr (by nlinarith))
  · rw [radialCutoff_fderiv_zero_outside hr (lt_of_not_ge hh), norm_zero]
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_bound (m : ℕ) (v w : E) :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 →
      ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ ≤ C * ‖y‖ ^ (-(m : ℝ) - 1) := by
  obtain ⟨C, hC, hK⟩ := newtonianEntry_fderiv_decay m v w
  obtain ⟨B, hB, hcut⟩ := radialCutoff_fderiv_weighted_bound (E := E)
  let A : ℝ := newtonianSizeConstant m * ‖v‖ * ‖w‖
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨C + A * B, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hφ := (contDiff_radialCutoff (E := E) r).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) y
  have h1φ : DifferentiableAt ℝ (fun z : E => 1 - radialCutoff r z) y := by
    simpa using! (differentiableAt_const (1 : ℝ)).sub hφ
  have hk := (contDiffAt_newtonianEntry m v w hy).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hentry : ‖newtonianEntry m v w y‖ ≤ A * ‖y‖ ^ (-(m : ℝ)) := by
    have h := newtonianEntry_bound m hy v w
    simpa only [newtonianEntry, Real.norm_eq_abs, A, mul_assoc, mul_left_comm, mul_comm] using h
  have hφsize : ‖1 - radialCutoff r y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one r y))]
    linarith [radialCutoff_nonneg r y]
  change ‖fderiv ℝ (fun z => (1 - radialCutoff r z) * newtonianEntry m v w z) y‖ ≤ _
  rw [fderiv_fun_mul h1φ hk, fderiv_const_sub]
  calc
    _ ≤ ‖(1 - radialCutoff r y) • fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y • -fderiv ℝ (radialCutoff r) y‖ := norm_add_le _ _
    _ = ‖1 - radialCutoff r y‖ * ‖fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y‖ * ‖fderiv ℝ (radialCutoff r) y‖ := by rw [norm_smul, norm_smul, norm_neg]
    _ ≤ 1 * (C * ‖y‖ ^ (-(m : ℝ) - 1)) + (A * ‖y‖ ^ (-(m : ℝ))) * (B / ‖y‖) :=
      add_le_add (mul_le_mul hφsize (hK y hy) (norm_nonneg _) zero_le_one)
        (mul_le_mul hentry (hcut r hr y hy) (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_sub hn, Real.rpow_one]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TruncationIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The weighted L¹ derivative bound for smooth far-field kernels. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem truncatedNewtonianEntry_weighted_fderiv (v w : E) :
    ∃ C > 0, ∀ (r α : ℝ) (μ : Measure E), μ.IsAddHaarMeasure →
      1 ≤ Module.finrank ℝ E → 0 < r → α < 1 →
      Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α) μ ∧
      (∫ y, ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α ∂μ) ≤
        C * (r / 2) ^ (α - 1) * rieszTailMass μ α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_fderiv_bound (Module.finrank ℝ E) v w
  refine ⟨C, hC, ?_⟩
  intro r α μ hμ hd hr hα
  let := hμ
  let S : Set E := {y | r / 2 < ‖y‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  let M : E → ℝ := S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hM : Integrable M μ := by
    exact (integrable_indicator_iff hS).mpr
      ((integrableOn_riesz_tail μ hd hα (by positivity : 0 < r / 2)).const_mul C)
  let F : E → ℝ := fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hFpos (y : E) : 0 ≤ F y := by dsimp [F] <;> positivity
  have hFM (y : E) : F y ≤ M y := by
    by_cases hy : y ∈ S
    · have hn : 0 < ‖y‖ := lt_trans (by positivity : 0 < r / 2) hy
      have hy0 := norm_pos_iff.mp hn
      simp only [M, Set.indicator_of_mem hy]
      calc
        F y ≤ (C * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ) - 1)) * ‖y‖ ^ α :=
          mul_le_mul_of_nonneg_right (hbound r hr y hy0) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by
          rw [show α - (Module.finrank ℝ E : ℝ) - 1 = (-(Module.finrank ℝ E : ℝ) - 1) + α by ring,
            Real.rpow_add hn]
          ring
    · have hn : ‖y‖ < r := by
        have : ‖y‖ ≤ r / 2 := le_of_not_gt hy
        linarith
      simp [F, M, hy, truncatedNewtonianEntry_fderiv_zero _ v w hr hn]
  have hi : Integrable F μ := hM.mono' hFmeas.aestronglyMeasurable (by
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFpos y)] using hFM y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, M y ∂μ := integral_mono_ae hi hM (Filter.Eventually.of_forall hFM)
    _ = _ := by
      rw [show M = S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) from rfl,
        integral_indicator hS, integral_const_mul, integral_riesz_tail μ α (by positivity : 0 < r / 2)]
      ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Convolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiating a scalar convolution on either its compact data or its smooth kernel. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem contDiff_scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) {k : ℕ∞} (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ContDiff ℝ k (scalarConvolution K f) :=
  hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf

theorem fderiv_scalarConvolution_data {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, K y * fderiv ℝ f (x - y) u := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    hK (hf.continuous_fderiv one_ne_zero) x
  change fderiv ℝ (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x u = _
  rw [(hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (K y) (fderiv ℝ f (x - y))) u = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem integral_convolution_fderiv_transfer {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f (x - y) u) = ∫ y, fderiv ℝ K y u * f (x - y) := by
  have hg : ContDiff ℝ 1 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_fderiv_compact K (fun y => f (x - y)) hK hg hgc u
  simp only [fderiv_reflect_translate f (hf.differentiable one_ne_zero),
    neg_apply, mul_neg, integral_neg] at h
  linarith

theorem fderiv_scalarConvolution_kernel {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, fderiv ℝ K y u * f (x - y) := by
  rw [fderiv_scalarConvolution_data K f hK.continuous.locallyIntegrable hf hfc x u,
    integral_convolution_fderiv_transfer K f hK hf hfc x u]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_NearCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The near contribution with a smooth cutoff has the expected r^α bound. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem integrable_nearSingularPart {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Measurable f) (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    Integrable (fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y) := by
  have hloc := locallyIntegrable_compensatedNewtonianEntry f x v w (by simpa using hm) hf hH hα hh volume
  simpa only [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport
    (contDiff_radialCutoff r).continuous (hasCompactSupport_radialCutoff hr)

theorem nearSingularPart_bound {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    |nearSingularPart f v w r x| ≤ H * newtonianSizeConstant m *
      rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 * r) ^ α * ‖v‖ * ‖w‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have he : nearSingularPart f v w r x =
      ∫ y in ball 0 (3 * r), radialCutoff r y * compensatedNewtonianEntry f x v w y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := by
      have : 3 * r ≤ ‖y‖ := le_of_not_gt (by simpa using hy)
      linarith
    rw [radialCutoff_zero hr hn, zero_mul]
  rw [he, ← Real.norm_eq_abs]
  have hi := (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (by simpa using hm) hα (3 * r)).const_mul
    (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  have hz : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  have hb : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)),
      ‖radialCutoff r y * compensatedNewtonianEntry f x v w y‖ ≤
      (H * newtonianSizeConstant m * ‖v‖ * ‖w‖) * ‖y‖ ^ (α - (m : ℝ)) := by
    filter_upwards [hz] with y hy
    calc
      _ = radialCutoff r y * ‖compensatedNewtonianEntry f x v w y‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg r y)]
      _ ≤ 1 * ‖compensatedNewtonianEntry f x v w y‖ :=
        mul_le_mul_of_nonneg_right (radialCutoff_le_one r y) (norm_nonneg _)
      _ ≤ _ := by simpa using compensatedNewtonianEntry_bound f x v w hH hh hy
  have h := norm_integral_le_of_norm_le hi (by simpa only [finrank_euclideanSpace_fin] using hb)
  rw [integral_const_mul, integral_riesz_majorant_ball volume α (by positivity : 0 < 3 * r)] at h
  simpa only [finrank_euclideanSpace_fin, mul_assoc, mul_comm, mul_left_comm] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RegularizedLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Dominated convergence for smooth Newtonian regularizations. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem tendsto_shiftedNewtonian_integral {m : ℕ} (hm : 2 ≤ m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialPower (1 - (m : ℝ) / 2) s y * g y)
      (𝓝[>] 0) (𝓝 (∫ y, newtonianKernel m y * g y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m), y ≠ 0 := by rw [ae_iff]; simp
  have hi : Integrable (fun y => newtonianKernel m y * ‖g y‖) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_newtonianKernel (show 1 ≤ m by omega)).integrable_smul_right_of_hasCompactSupport
        hg.norm hgc.norm
  apply tendsto_integral_filter_of_dominated_convergence (fun y => newtonianKernel m y * ‖g y‖)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((contDiff_shiftedRadialPower _ hs).continuous).mul hg).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hzero] with y hy
    have hs' : 0 < s := hs
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 1 - (m : ℝ) / 2 ≤ 0 := by linarith
    have hn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [shiftedRadialPower, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos hn (by linarith) hp
  · exact hi
  · filter_upwards [hzero] with y hy
    have hn : ‖y‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hy))
    have ht : ContinuousAt (fun s : ℝ => (s + ‖y‖ ^ 2) ^ (1 - (m : ℝ) / 2)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simpa using hn))
    simpa only [shiftedRadialPower, newtonianKernel, radialPower, zero_add] using
      (ht.tendsto.mono_left nhdsWithin_le_nhds).mul_const (g y)

theorem shiftedNewtonian_compensated_bound {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {H α s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s)
    (hf : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ‖(f (x - y) - f x) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w‖ ≤
      H * newtonianSizeConstant m * ‖v‖ * ‖w‖ * ‖y‖ ^ (α - (m : ℝ)) := by
  rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
  calc
    _ ≤ (H * ‖y‖ ^ α) * (newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖) :=
      mul_le_mul (hf y) (shiftedNewtonianHessian_bound m hs hy v w) (norm_nonneg _)
        (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by
      rw [show α - (m : ℝ) = α + -(m : ℝ) by ring, Real.rpow_add (norm_pos_iff.mpr hy)]
      ring

theorem tendsto_shiftedNewtonian_compensated {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (x v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f (x - y) - f x) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by simpa using hm
  have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => H * newtonianSizeConstant m * ‖v‖ * ‖w‖ * ‖y‖ ^ (α - (m : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
      (continuous_shiftedRadialHessian_apply _ hs v w).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hzero] with y hy
    exact shiftedNewtonian_compensated_bound f x v w hH (le_of_lt hs) hholder hy
  · simpa only [finrank_euclideanSpace_fin] using
      (integrableOn_riesz_majorant volume hd hα R).const_mul
        (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  · filter_upwards [hzero] with y hy
    have ht := (tendsto_shiftedRadialHessian (1 - (m : ℝ) / 2) hy v w).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have he : newtonianSecond m y = radialPowerHessian (1 - (m : ℝ) / 2) y := by
      exact second_fderiv_radialPower _ hy
    simpa only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, he] using
      ht.const_mul (f (x - y) - f x)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_DeltaMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The point-mass coefficient in the distributional Newtonian Hessian. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem newtonian_radial_flux_at_zero (m : ℕ) {R : ℝ} (hR : 0 < R) :
    2 * (1 - (m : ℝ) / 2) * R ^ m * (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = 2 - m := by
  have he : (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = R ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  rw [he, ← Real.rpow_natCast R m]
  calc
    _ = 2 * (1 - (m : ℝ) / 2) * (R ^ (m : ℝ) * R ^ (-(m : ℝ))) := by ring
    _ = 2 * (1 - (m : ℝ) / 2) * 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    _ = _ := by ring

theorem tendsto_shiftedNewtonian_mass {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      shiftedRadialHessian (1 - (m : ℝ) / 2) s y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (𝓝[>] 0)
      (𝓝 (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)) := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, if_true]
    have hp : ContinuousAt (fun s : ℝ => (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const
        (Or.inl (by simpa using (sq_pos_of_pos hR).ne'))
    have hc : ContinuousAt (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul hp)
    have ht := hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have ht' : Tendsto (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)))
        (𝓝[>] 0) (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m))) := by
      simpa only [zero_add, newtonian_radial_flux_at_zero m hR] using ht
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (shiftedRadialHessian_ball_mass hm _ hs hR.le i).symm
  · simp only [ite_eq_right hij]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun s => (shiftedRadialHessian_ball_offDiagonal _ s R i j hij).symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Distribution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual distributional Hessian of the Newtonian kernel, with its delta term. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem shiftedRadialHessian_test_split {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (R : ℝ)
    (hsp : Function.support f ⊆ ball 0 R) (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialHessian p s y v w * f y) =
      (∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w) +
        f 0 * ∫ y in ball 0 R, shiftedRadialHessian p s y v w := by
  have hK := continuous_shiftedRadialHessian_apply p hs v w
  have hi1 : IntegrableOn (fun y => (f y - f 0) * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ ((hf.sub continuous_const).mul hK) R
  have hi2 : IntegrableOn (fun y => f 0 * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ (continuous_const.mul hK) R
  calc
    _ = ∫ y in ball 0 R, shiftedRadialHessian p s y v w * f y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : f y = 0 := by contrapose! hy; exact hsp hy
      simp [hz]
    _ = ∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w +
        f 0 * shiftedRadialHessian p s y v w := by
      congr 1
      funext y
      ring
    _ = _ := by rw [integral_add hi1 hi2, integral_const_mul]

theorem tendsto_shiftedNewtonian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f y - f 0) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m v w y)) := by
  have hh : ∀ y, |(fun z => f (-z)) (0 - y) - (fun z => f (-z)) 0| ≤ H * ‖y‖ ^ α := by
    simpa using hholder
  simpa only [zero_sub, neg_neg, neg_zero, compensatedNewtonianEntry,
    finrank_euclideanSpace_fin, newtonianEntry] using
      tendsto_shiftedNewtonian_compensated hm (fun z => f (-z))
        (hf.comp measurable_neg) 0 v w hH hα hh R

theorem tendsto_shiftedNewtonian_hessian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialHessian (1 - (m : ℝ) / 2) s y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) * f y) (𝓝[>] 0)
      (𝓝 ((∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0))) := by
  have hT := tendsto_shiftedNewtonian_test hm f hf.measurable
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) hH hα hholder R
  have hM := (tendsto_shiftedNewtonian_mass hm hR i j).const_mul (f 0)
  apply (hT.add hM).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_test_split _ hs f hf R hsp _ _).symm

theorem newtonian_distribution_hessian_of_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hcompact : HasCompactSupport (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hfc.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp)
  have hL := tendsto_shiftedNewtonian_integral hm (fun y => fderiv ℝ (fderiv ℝ f) y v w) hc hcompact
  have hR' := tendsto_shiftedNewtonian_hessian_test (show 1 ≤ m by omega) f hf.continuous
    hH hα hR hholder hsp i j
  apply tendsto_nhds_unique hL
  apply hR'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_green _ hs f hf hfc v w).symm

theorem newtonian_distribution_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsp : Function.support f ⊆ ball 0 R) (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  apply newtonian_distribution_hessian_of_holder hm f hf hfc C.coe_nonneg zero_lt_one hR ?_ hsp i j
  intro y
  simpa [Real.rpow_one, dist_eq_norm] using hC.dist_le_mul y 0

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PotentialHessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the actual Newtonian potential Hessian, including its point-mass term. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem newtonianPotential_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      (∫ y in ball 0 R, compensatedNewtonianEntry f x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hg : ContDiff ℝ 2 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := newtonian_distribution_hessian hm (fun y => f (x - y)) hg hgc hR hsp i j
  rw [second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) f hf hfc]
  simpa only [newtonianPotential, second_fderiv_reflect_translate f hf,
    compensatedNewtonianEntry, finrank_euclideanSpace_fin, newtonianEntry, sub_zero] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Poisson
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Newtonian potential genuinely solves the Poisson equation. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_coordinate {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian f : EuclideanSpace ℝ (Fin m) → ℝ) x =
      ∑ i : Fin m, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

theorem newtonianEntry_trace {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    (∑ i : Fin m, newtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
  have h := laplacian_newtonianKernel hy
  simpa only [finrank_euclideanSpace_fin, laplacian_coordinate, newtonianEntry, newtonianSecond] using h

theorem laplacian_newtonianPotential {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian (newtonianPotential f) : EuclideanSpace ℝ (Fin m) → ℝ) x =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) * f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hi (i : Fin m) : IntegrableOn (compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (ball 0 R) :=
    integrableOn_compensatedNewtonianEntry f x _ _ (by simpa using (show 1 ≤ m by omega))
      hf.continuous.measurable C.coe_nonneg zero_lt_one hh volume R
  have hz : (∫ y in ball 0 R, ∑ i : Fin m, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
    apply integral_eq_zero_of_ae
    have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simp only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, ← Finset.mul_sum]
    change (f (x - y) - f x) * (∑ i : Fin m, newtonianEntry m
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0
    rw [newtonianEntry_trace hy, mul_zero]
  rw [laplacian_coordinate]
  simp_rw [newtonianPotential_hessian hm f hf hfc x hR hsp', ite_true]
  rw [Finset.sum_add_distrib, ← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi i), hz]
  simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TruncationCancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The radially truncated Newtonian Hessian still has zero mean on every centered ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem radialCutoff_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) : radialCutoff r x = radialCutoff r y := by
  simp only [radialCutoff, norm_smul, h]

theorem truncatedNewtonianEntry_coordinate {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin m)) :
    truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r y =
      (1 - radialCutoff r y) * ((2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j) := by
  by_cases hy : y = 0
  · subst y
    simp [truncatedNewtonianEntry,
      radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
  · rw [truncatedNewtonianEntry, newtonianEntry_coordinate i j y hy]

theorem truncatedNewtonianEntry_ball_offDiagonal {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let K := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, Ne.symm hij]
  have hK (y : EuclideanSpace ℝ (Fin m)) : K (e y) = -K y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i j hr, truncatedNewtonianEntry_coordinate i j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei, hej, ite_eq_right hij]
    ring
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator K)
  have heq : (fun y => (ball 0 R).indicator K (e y)) = fun y => -((ball 0 R).indicator K y) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_neg, integral_indicator measurableSet_ball] at he
  change (∫ y in ball 0 R, K y) = 0
  linarith

theorem truncatedNewtonianEntry_ball_diag_eq {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) r y) =
    ∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let K (i : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hK (y : EuclideanSpace ℝ (Fin m)) : K i (e y) = K j y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i i hr, truncatedNewtonianEntry_coordinate j j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei]
    simp only [ite_true, if_true]
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator (K i))
  have heq : (fun y => (ball 0 R).indicator (K i) (e y)) = (ball 0 R).indicator (K j) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at he
  exact he.symm

theorem truncatedNewtonianEntry_ball {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  by_cases hij : i = j
  · subst j
    let K (j : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
    have hi (j : Fin m) : IntegrableOn (K j) (ball 0 R) :=
      integrableOn_continuous_ball _ (contDiff_truncatedNewtonianEntry m _ _ hr).continuous R
    have htrace (y : EuclideanSpace ℝ (Fin m)) : ∑ j, K j y = 0 := by
      by_cases hy : y = 0
      · subst y
        simp [K, truncatedNewtonianEntry,
          radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
      · dsimp [K, truncatedNewtonianEntry]
        rw [← Finset.mul_sum, newtonianEntry_trace hy, mul_zero]
    have hsum : (m : ℝ) * (∫ y in ball 0 R, K i y) = 0 := by
      calc
        _ = ∑ j : Fin m, ∫ y in ball 0 R, K j y := by
          dsimp [K]
          simp_rw [truncatedNewtonianEntry_ball_diag_eq _ i hr R]
          simp
        _ = ∫ y in ball 0 R, ∑ j : Fin m, K j y :=
          (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hi j).symm
        _ = 0 := by simp [htrace]
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (show m ≠ 0 by have := i.isLt; omega))
  · exact truncatedNewtonianEntry_ball_offDiagonal i j hij hr R

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Decomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact near/far decomposition of the actual Newtonian Hessian. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem compensated_ball_split {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r R : ℝ} (hr : 0 < r) (hR : 2 * r ≤ R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) :
    (∫ y in ball 0 R, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  let N := fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y
  let K := truncatedNewtonianEntry m v w r
  let F := fun y => K y * f (x - y)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hN : Integrable N := integrable_nearSingularPart hm f hf.continuous.measurable x v w hr C.coe_nonneg zero_lt_one hh
  have hK : Continuous K := (contDiff_truncatedNewtonianEntry m v w hr).continuous
  have hFc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hF : Integrable F := (hK.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hFc.mul_left
  have hKi : IntegrableOn K (ball 0 R) := integrableOn_continuous_ball K hK R
  have he : compensatedNewtonianEntry f x v w = fun y => N y + F y - f x * K y := by
    funext y
    simp only [N, F, K, truncatedNewtonianEntry, compensatedNewtonianEntry,
      finrank_euclideanSpace_fin, newtonianEntry]
    ring
  have hNball : (∫ y in ball 0 R, N y) = nearSingularPart f v w r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := hR.trans (le_of_not_gt (by simpa using hy))
    simp only [N, radialCutoff_zero hr hn, zero_mul]
  have hFball : (∫ y in ball 0 R, F y) = scalarConvolution K f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : f (x - y) = 0 := by contrapose! hy; exact hsp hy
    simp [F, hz]
  change (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y) = _
  have hNF : IntegrableOn (fun y => N y + F y) (ball 0 R) := hN.integrableOn.add hF.integrableOn
  have hconst : IntegrableOn (fun y => f x * K y) (ball 0 R) := hKi.const_mul _
  rw [he, integral_sub hNF hconst,
    integral_add hN.integrableOn hF.integrableOn, integral_const_mul, hNball, hFball]
  have hz : (∫ y in ball 0 R, K y) = 0 := truncatedNewtonianEntry_ball i j hr R
  rw [hz, mul_zero, sub_zero]

theorem newtonianPotential_hessian_near_far {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt (2 * r) 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  rw [newtonianPotential_hessian hm f hf hfc x (by linarith) hsp',
    compensated_ball_split (show 1 ≤ m by omega) f (hf.of_le (by norm_num)) hfc x i j hr hR.le hsp']

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_FarConvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cancellation in the derivative of the smooth far-field convolution. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder

theorem integrable_truncated_fderiv {m : ℕ} (hm : 1 ≤ m)
    (v w u : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  have hi : Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖) := by
    simpa using (hbound r 0 volume inferInstance (by simpa using hm) hr zero_lt_one).1
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    ((contDiff_truncatedNewtonianEntry m v w hr).continuous_fderiv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply continuous_const
  exact (hi.mul_const ‖u‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)

theorem fderiv_farConvolution_compensated {m : ℕ} (hm : 1 ≤ m)
    (v w : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x u =
      ∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x) := by
  have hK : ContDiff ℝ 1 (truncatedNewtonianEntry m v w r) :=
    (contDiff_truncatedNewtonianEntry m v w hr).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hi1 : Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u * f (x - y)) :=
    (hc.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgc.mul_left
  have hi2 := (integrable_truncated_fderiv hm v w u hr).mul_const (f x)
  rw [fderiv_scalarConvolution_kernel _ f hK hf hfc x u]
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, integral_mul_const, truncatedNewtonianEntry_fderiv_integral_zero m v w u hr volume,
    zero_mul, sub_zero]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_FarDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exponent-preserving derivative estimate for the far convolution. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder

theorem farConvolution_fderiv_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ x, (∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) →
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc x hh
  have hi0 := hbound r α volume inferInstance (by simpa using hm) hr hα
  simp only [finrank_euclideanSpace_fin] at hi0
  have hT := rieszTailMass_nonneg (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [fderiv_farConvolution_compensated hm v w hr f hf hfc x u]
  have hb : ∀ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x)‖ ≤
      (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
    calc
      _ ≤ (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖u‖) * (H * ‖y‖ ^ α) :=
        mul_le_mul ((fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)
          (hh y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ y, (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) :=
      norm_integral_le_of_norm_le (hi0.1.const_mul _) (Filter.Eventually.of_forall hb)
    _ = (H * ‖u‖) * ∫ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α :=
      integral_const_mul _ _
    _ ≤ (H * ‖u‖) * (C * (r / 2) ^ (α - 1) * rieszTailMass volume α) :=
      mul_le_mul_of_nonneg_left hi0.2 (by positivity)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_FarLipschitz
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The smooth far contribution is Lipschitz at the scale r^(α−1). -/

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

theorem farConvolution_difference_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
        scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤
        (H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * ‖z - x‖ := by
  obtain ⟨C, hC, hbound⟩ := farConvolution_fderiv_bound hm v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc hh x z
  have hF : ContDiff ℝ 1 (scalarConvolution (truncatedNewtonianEntry m v w r) f) :=
    contDiff_scalarConvolution _ f (contDiff_truncatedNewtonianEntry m v w hr).continuous.locallyIntegrable hf hfc
  have hb (a : EuclideanSpace ℝ (Fin m)) (_ha : a ∈ (univ : Set (EuclideanSpace ℝ (Fin m)))) :
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) a‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
    apply hbound r α H hr hα hH f hf hfc a
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => hF.differentiable one_ne_zero a) hb (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m))))
    (mem_univ x) (mem_univ z)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Sharp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exponent-preserving Newtonian Schauder estimate for compact C² data.
The estimate is on the actual second Fréchet derivative, not a formal singular integral. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem schauder_scale_identity {r : ℝ} (hr : 0 < r) (α : ℝ) :
    (r / 2) ^ (α - 1) * r = (1 / 2 : ℝ) ^ (α - 1) * r ^ α := by
  rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
    Real.mul_rpow (by positivity) hr.le, mul_assoc,
    ← Real.rpow_add_one hr.ne', sub_add_cancel]

theorem newtonianPotential_hessian_entry_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (i j : Fin m) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
        C * H * ‖z - x‖ ^ α := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨B, hB, hfar⟩ := farConvolution_difference_bound (show 1 ≤ m by omega) v w
  let N : ℝ := newtonianSizeConstant m *
    rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 : ℝ) ^ α
  let F : ℝ := B * (1 / 2 : ℝ) ^ (α - 1) *
    rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  let D : ℝ := if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg _ _)) (Real.rpow_nonneg (by norm_num) _)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (by norm_num) _))
    (rieszTailMass_nonneg _ _)
  refine ⟨2 * N + F + |D| + 1, by positivity, ?_⟩
  intro f hf hfc H hH hh x z
  by_cases hxz : z = x
  · simp [hxz, Real.zero_rpow hα.ne']
  have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  let r := ‖z - x‖
  have hinc (a : EuclideanSpace ℝ (Fin m)) : ∀ y, |f (a - y) - f a| ≤ H * ‖y‖ ^ α := by
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  have hnear (a : EuclideanSpace ℝ (Fin m)) : |nearSingularPart f v w r a| ≤ N * H * r ^ α := by
    have hn := nearSingularPart_bound (show 1 ≤ m by omega) f a v w hr hH hα (hinc a)
    have hv : ‖v‖ = 1 := by simp [v]
    have hw : ‖w‖ = 1 := by simp [w]
    rw [hv, hw, mul_one, mul_one, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le] at hn
    simpa only [N, mul_assoc, mul_comm, mul_left_comm] using hn
  have hfd : |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
      scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤ F * H * r ^ α := by
    have ht := hfar r α H hr hα1 hH f (hf.of_le (by norm_num)) hfc hh x z
    have he : (H * B * (r / 2) ^ (α - 1) * rieszTailMass
        (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * r = F * H * r ^ α := by
      calc
        _ = H * B * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α *
            ((r / 2) ^ (α - 1) * r) := by ring
        _ = _ := by rw [schauder_scale_identity hr]; dsimp [F] <;> ring
    exact he ▸ ht
  have hd : |(f z - f x) * D| ≤ |D| * H * r ^ α := by
    rw [abs_mul]
    calc
      _ ≤ (H * r ^ α) * |D| := mul_le_mul_of_nonneg_right (hh z x) (abs_nonneg D)
      _ = _ := by ring
  change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z v w -
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w| ≤ _
  rw [newtonianPotential_hessian_near_far hm f hf hfc z i j hr,
    newtonianPotential_hessian_near_far hm f hf hfc x i j hr]
  change |nearSingularPart f v w r z + scalarConvolution (truncatedNewtonianEntry m v w r) f z + f z * D -
    (nearSingularPart f v w r x + scalarConvolution (truncatedNewtonianEntry m v w r) f x + f x * D)| ≤ _
  calc
    _ = |(nearSingularPart f v w r z - nearSingularPart f v w r x) +
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x) + (f z - f x) * D| := by congr 1; ring
    _ ≤ (|nearSingularPart f v w r z| + |nearSingularPart f v w r x|) +
        |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x| + |(f z - f x) * D| := by
      have h1 := abs_add_le
        (nearSingularPart f v w r z - nearSingularPart f v w r x +
          (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
            scalarConvolution (truncatedNewtonianEntry m v w r) f x)) ((f z - f x) * D)
      have h2 := abs_add_le (nearSingularPart f v w r z - nearSingularPart f v w r x)
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x)
      have h3 := abs_sub (nearSingularPart f v w r z) (nearSingularPart f v w r x)
      linarith only [h1, h2, h3]
    _ ≤ (2 * N + F + |D|) * H * r ^ α := by linarith [hnear z, hnear x]
    _ ≤ (2 * N + F + |D| + 1) * H * ‖z - x‖ ^ α := by
      dsimp [r]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Bilinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate estimates imply a genuine operator-norm Schauder estimate. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem euclidean_bilinear_expansion {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) :
    A v w = ∑ i : Fin m, ∑ j : Fin m, (v i * w j) *
      A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have hw : (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w
  calc
    _ = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ))
        (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem euclidean_bilinear_norm_le_sum {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i : Fin m, ∑ j : Fin m,
      |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [euclidean_bilinear_expansion, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(v i * w j) * A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| * ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hw : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
      nlinarith [mul_le_mul hv hw (abs_nonneg (w j)) (norm_nonneg v),
        abs_nonneg (A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))]
    _ = _ := by simp only [Finset.sum_mul]

theorem newtonianPotential_hessian_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  choose C hC hbound using newtonianPotential_hessian_entry_holder hm hα hα1
  have hsum : 0 ≤ ∑ i, ∑ j, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
  refine ⟨(∑ i, ∑ j, C i j) + 1, by linarith, ?_⟩
  intro f hf hfc H hH hh x z
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
          fderiv ℝ (fderiv ℝ (newtonianPotential f)) x)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C i j * H * ‖z - x‖ ^ α := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa using hbound i j f hf hfc H hH hh x z
    _ = (∑ i, ∑ j, C i j) * H * ‖z - x‖ ^ α := by simp only [Finset.sum_mul]
    _ ≤ ((∑ i, ∑ j, C i j) + 1) * H * ‖z - x‖ ^ α := by
      gcongr
      linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Mollification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positive mollification preserves the Hölder constant, with a quantitative approximation error. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem contDiff_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothData φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

theorem hasCompactSupport_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    HasCompactSupport (smoothData φ f) :=
  φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ) hfc

theorem smoothData_holder {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x z : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - smoothData φ f z| ≤ H * ‖x - z‖ ^ α := by
  have hi (a : EuclideanSpace ℝ (Fin m)) : Integrable (fun y => φ.normed volume y * f (a - y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable a
  change |(∫ y, φ.normed volume y * f (x - y)) - (∫ y, φ.normed volume y * f (z - y))| ≤ _
  rw [← integral_sub (hi x) (hi z), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y, ‖φ.normed volume y * f (x - y) - φ.normed volume y * f (z - y)‖ ≤
      φ.normed volume y * (H * ‖x - z‖ ^ α) := by
    filter_upwards with y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    have he : x - y - (z - y) = x - z := by abel
    simpa only [he] using hh (x - y) (z - y)
  have hb := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (H * ‖x - z‖ ^ α)) hbound
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using hb

theorem smoothData_error {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - f x| ≤ H * φ.rOut ^ α := by
  have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
    (x₀ := x) (ε := H * φ.rOut ^ α) (fun y hy => ?_)
  · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
  · rw [dist_eq_norm, Real.norm_eq_abs]
    exact (hh y x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_ball, dist_eq_norm] using hy.le) hα) hH)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_MollificationDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual derivative commutation and convergence for the positive mollifiers. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace OAI.Analysis.PDE.Schauder

theorem standardMollifier_radius_tendsto (m : ℕ) :
    Tendsto (fun k => (standardMollifier m k).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (smoothData φ f) x v = smoothData φ (fun y => fderiv ℝ f y v) x :=
  fderiv_scalarConvolution_data _ f φ.continuous_normed.locallyIntegrable hf hfc x v

theorem second_fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ f)) x v w =
      smoothData φ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hDU : ContDiff ℝ 1 (fderiv ℝ (smoothData φ f)) :=
    (contDiff_smoothData φ f hf.continuous).fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he : (fun y => fderiv ℝ (smoothData φ f) y w) = smoothData φ (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_smoothData φ f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_smoothData φ _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)

theorem smoothData_tendsto {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => smoothData (standardMollifier m k) f x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (standardMollifier_radius_tendsto m) hf x

theorem second_fderiv_smoothData_tendsto {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) f)) x v w)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) x v w)) := by
  simp_rw [second_fderiv_smoothData _ f hf hfc]
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact smoothData_tendsto _ ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PoissonInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A normalized, genuine inverse of the Euclidean Laplacian on compact smooth data. -/

noncomputable section
open _root_.MeasureTheory Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem poissonNormalization_ne_zero {m : ℕ} (hm : 3 ≤ m) : poissonNormalization m ≠ 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_ne_zero (mul_ne_zero (by linarith) hV.ne') (by linarith)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PoissonSharp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exponent-preserving Schauder estimate for the genuine inverse Laplacian. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem second_fderiv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (c • f)) x = c • fderiv ℝ (fderiv ℝ f) x := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (c • f) = c • fderiv ℝ f := by
    funext y
    exact fderiv_const_smul (hf.differentiable (by norm_num) y) c
  rw [he]
  exact fderiv_const_smul (hDf.differentiable one_ne_zero x) c

theorem poissonPotential_hessian_holder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_hessian_holder (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh x z) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Representation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Newtonian inverse is also a left inverse on compactly supported C² functions. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem newtonianPotential_laplacian {m : ℕ} (hm : 2 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x : EuclideanSpace ℝ (Fin m)) :
    newtonianPotential (laplacian u) x = poissonNormalization m * u x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => newtonianKernel m y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) := by
    apply newtonianPotential_integrable (show 1 ≤ m by omega)
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) _ _ x
    · exact (hDD.clm_apply continuous_const).clm_apply continuous_const
    · exact ((huc.fderiv ℝ).fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (by simp)
  calc
    _ = ∫ y, ∑ i : Fin m, newtonianKernel m y *
        fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
      simp only [newtonianPotential, laplacian_coordinate, Finset.mul_sum]
    _ = ∑ i : Fin m, newtonianPotential (fun y => fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) x :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = laplacian (newtonianPotential u) x := by
      rw [laplacian_coordinate]
      apply Finset.sum_congr rfl
      intro i hi
      exact (second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) u hu huc x _ _).symm
    _ = _ := laplacian_newtonianPotential hm u hu huc x

theorem poissonPotential_laplacian {m : ℕ} (hm : 3 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    poissonPotential (laplacian u) = u := by
  funext x
  change (poissonNormalization m)⁻¹ * newtonianPotential (laplacian u) x = u x
  rw [newtonianPotential_laplacian (show 2 ≤ m by omega) u hu huc,
    ← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]

theorem contDiff_laplacian_of_four {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 4 u) : ContDiff ℝ 2 (laplacian u) := by
  have hD : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ContDiff.sum fun i _ => (hDD.clm_apply contDiff_const).clm_apply contDiff_const

theorem hasCompactSupport_laplacian {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (huc : HasCompactSupport u) : HasCompactSupport (laplacian u) := by
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ((huc.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      ∑ i : Fin m, A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (by simp)

theorem compact_schauder_estimate {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 4 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := poissonPotential_hessian_holder hm hα hα1
  refine ⟨C, hC, ?_⟩
  intro u hu huc H hH hh x z
  have h := hb (laplacian u) (contDiff_laplacian_of_four u hu) (hasCompactSupport_laplacian u huc) H hH hh x z
  rw [poissonPotential_laplacian hm u (hu.of_le (by norm_num)) huc] at h
  exact h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The sharp compact-support Schauder estimate requires only C² of the solution. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem continuous_laplacian_of_two {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const

theorem laplacian_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    laplacian (smoothData φ u) = smoothData φ (laplacian u) := by
  funext x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => φ.normed volume y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed ((hDD.clm_apply continuous_const).clm_apply continuous_const).locallyIntegrable x
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_smoothData φ u hu huc]
  simp only [smoothData, scalarConvolution]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [laplacian_coordinate, Finset.mul_sum]

theorem compact_schauder_estimate_C2 {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate hm hα hα1
  refine ⟨(m : ℝ) * m * C + 1, by positivity, ?_⟩
  intro u hu huc H hH hh x z
  have hk (k : ℕ) : ‖fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
      fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
    apply hb _ ((contDiff_smoothData _ u hu.continuous).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (hasCompactSupport_smoothData _ u huc) H hH
    intro a b
    rw [laplacian_smoothData _ u hu huc]
    exact smoothData_holder _ _ (continuous_laplacian_of_two u hu) hh a b
  have he (i j : Fin m) : |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖z - x‖ ^ α := by
    have ht := ((second_fderiv_smoothData_tendsto u hu huc z
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).sub
      (second_fderiv_smoothData_tendsto u hu huc x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))).abs
    have hb' (k : ℕ) := (euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
       fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x) i j).trans (hk k)
    simpa using le_of_tendsto ht (Eventually.of_forall fun k => by simpa using hb' k)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C * H * ‖z - x‖ ^ α :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (m : ℝ) * m * C * H * ‖z - x‖ ^ α := by simp <;> ring
    _ ≤ ((m : ℝ) * m * C + 1) * H * ‖z - x‖ ^ α := by gcongr; linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real linear changes of variables for the actual Hessian and the elliptic operator. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem bilinear_norm_le_pullback {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ v w, A v w = B (L v) (L w)) :
    ‖A‖ ≤ ‖B‖ * ‖L‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [h]
  calc
    _ ≤ ‖B (L v)‖ * ‖L w‖ := (B (L v)).le_opNorm _
    _ ≤ (‖B‖ * ‖L v‖) * ‖L w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by gcongr <;> exact L.le_opNorm _
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Lower-order interpolation obtained by differentiating a positive mollifier. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem smoothData_hessian_kernel {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w =
      ∫ y, fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y) := by
  rw [second_fderiv_smoothData φ u hu huc]
  have hg : ContDiff ℝ 2 (fun y => u (x - y)) := hu.comp (contDiff_const.sub contDiff_id)
  have hgc := huc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_second_fderiv_compact (φ.normed volume) (fun y => u (x - y))
    φ.contDiff_normed hg hgc v w
  simpa only [smoothData, scalarConvolution, second_fderiv_reflect_translate u hu] using h

theorem mollifier_hessian_integrable {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (v w : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (φ.normed volume)) y v w) := by
  have hK : ContDiff ℝ 2 (φ.normed volume) := φ.contDiff_normed
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ.normed volume)) := hK.fderiv_right (by norm_num)
  exact ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const).integrable_of_hasCompactSupport
    (((φ.hasCompactSupport_normed.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem mollifier_hessian_bound {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, |u x| ≤ M) (x v w : EuclideanSpace ℝ (Fin m)) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y => M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h

theorem hessian_interpolation_mollifier {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' (a b : EuclideanSpace ℝ (Fin m)) :
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a - b‖ ^ α :=
      (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans (hh a b)
    have he := smoothData_error φ (fun y => fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x
    rw [← second_fderiv_smoothData φ u hu huc x v w] at he
    have hb := mollifier_hessian_bound φ u hu huc hM hbound x v w
    have ht' := abs_add_le (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w)
    rw [sub_add_cancel, abs_sub_comm] at ht'
    exact ht'.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B] <;> ring

theorem hessian_interpolation {m : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun k => (m : ℝ) * m * (standardMollifier m k).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul ((m : ℝ) * m)
  obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := hessian_interpolation_mollifier (standardMollifier m k) hα.le
  refine ⟨B + 1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x
  exact (hb u hu huc H M hH hM hbound hh x).trans
    (add_le_add (mul_le_mul_of_nonneg_right hk.le hH) (mul_le_mul_of_nonneg_right (by linarith) hM))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Perturbation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative frozen-coefficient perturbation estimate. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_sub_nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian u x - nondivergenceOperator A u x =
      ∑ i : Fin m, ∑ j : Fin m, ((if i = j then 1 else 0) - A x i j) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp [nondivergenceOperator, laplacian_coordinate]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoordinateTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    OAI.Analysis.PDE.Schauder.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

theorem fullValue_eq_extension (u : FullSpaceC2 E α) :
    fullValue u = boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) := by
  funext x
  exact (boundedZeroExtension_apply _ (mem_univ x)).symm

theorem contDiff_fullValue (u : FullSpaceC2 E α) : ContDiff ℝ 2 (fullValue u) := by
  rw [fullValue_eq_extension]
  exact contDiffOn_univ.mp (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value isOpen_univ u)

theorem fullValue_second (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fderiv ℝ (fullValue u)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2

attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedSpace
theorem fullValue_second_holder (u : FullSpaceC2 E α) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x - fderiv ℝ (fderiv ℝ (fullValue u)) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
  rw [fullValue_second, fullValue_second]
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder u ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩

attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedGroup
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The derivative of the gradient is the Riesz representative of the
genuine second Fréchet derivative. -/
theorem inner_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem fderiv_gradient_isSymmetric {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_RankOneFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TraceDual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]

omit [FiniteDimensional ℝ E] in
theorem symmetricTraceDual_isSymmetric {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (symmetricTraceDual b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (symmetricTraceDual b L x) y =
    inner ℝ x (symmetricTraceDual b L y)
  simp only [symmetricTraceDual, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring

theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RealOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

theorem operatorCoordinateMatrix_fderiv_gradient {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) :
    operatorCoordinateMatrix (fderiv ℝ (gradient f) x) = realHessian f x := by
  ext i j
  exact OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (coordinateVector i) (coordinateVector j)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Normal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_form_factor_of_kernel (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne

/-- The derivative of a function vanishing on a regular level set kills every
tangent vector. The tangent parametrization is supplied by the implicit
function theorem, rather than assumed. -/
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval

theorem level_set_gradient_factor [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply linear_form_factor_of_kernel _ _ hrne
  intro v hv
  exact level_set_derivative_zero hr hrne hu.hasFDerivAt hzero hv

/-- On the tangent space of a regular zero boundary, the real Hessians obey
the same proportionality as the gradients. No boundary chart is an input. -/
theorem level_set_tangent_hessian [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (directionalDerivative r q) :=
    contDiff_directionalDerivative hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (directionalDerivative u q) :=
    contDiff_directionalDerivative hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, directionalDerivative r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      directionalDerivative r w y * directionalDerivative u z y -
        directionalDerivative u w y * directionalDerivative r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [directionalDerivative, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [directionalDerivative, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (directionalDerivative r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := directionalDerivative_twice hr p q x
  have huu (p q : E) : fderiv ℝ (directionalDerivative u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := directionalDerivative_twice hu p q x
  have huz : directionalDerivative u z x = 0 := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : directionalDerivative u w x = a * fderiv ℝ r x w := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [directionalDerivative, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Flattening
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine boundary-flattening chart obtained from the inverse function
theorem.  Its differential at the base point is the identity. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]

theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring

theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)

theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h

/-- Near every regular level point there is a C³ inverse chart taking the
linear half-space exactly to the original sublevel domain. -/
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackEllipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pullbackEllipticOperator_form (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (pullbackEllipticOperator T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Pullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order chain rule in the real Hessian-operator form. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem inner_fderiv_gradient_at {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_linear_comp (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    second_fderiv_comp L.contDiff.contDiffAt hg v w

theorem hessianOperator_comp {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hcomp,
    ContinuousLinearMap.adjoint_inner_left, inner_fderiv_gradient_at hu,
    inner_fderiv_gradient_at hlin,
    second_fderiv_linear_comp _ hg]
  exact second_fderiv_comp hu hg v w

/-- The principal part transforms by Jacobian congruence; the remaining
term is exactly the old operator applied to the frozen differential of u
acting on the coordinate map. -/
theorem ellipticTrace_comp (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ellipticTrace A (fun y => u (g y)) x =
      ellipticTrace (fun _ => pullbackEllipticOperator (fderiv ℝ g x) (A x)) u (g x) +
      ellipticTrace A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold ellipticTrace
  rw [hessianOperator_comp hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_norm_bound {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

theorem hessian_linear_comp_norm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [inner_fderiv_gradient_at hk, second_fderiv_linear_comp L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (second_fderiv_norm_bound x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Normal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Recovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normal-normal recovery is stable under a bounded inverse chart and an
explicit lower-order change-of-coordinate error. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith

theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InversePullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]

theorem inverse_jacobian_of_local_right_inverse {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply clm_left_inverse_comm
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he

theorem pullbackEllipticOperator_comp (D J A : E →L[ℝ] E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) =
      pullbackEllipticOperator (D.comp J) A := by
  ext v
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_comp]

theorem pullbackEllipticOperator_inverse (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) = A := by
  rw [pullbackEllipticOperator_comp, hDJ]
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_id]

theorem ellipticTrace_inverse_pullback (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    ellipticTrace A u (F y) +
      ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [ellipticTrace_comp _ hu hF]
  rw [pullbackEllipticOperator_inverse _ _ _
    (inverse_jacobian_of_local_right_inverse hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem toDual_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact inner_fderiv_gradient hf x v w

theorem norm_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← toDual_fderiv_gradient hf x v]
  exact ((toDual ℝ E).norm_map _).symm

theorem norm_fderiv_gradient_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← toDual_fderiv_gradient hf x v, ← toDual_fderiv_gradient hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Correction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The lower-order term in a tangent-field normal derivative is genuinely
Lipschitz under the already available C² bounds. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem second_fderiv_norm_le_iterated {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

end Norms

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Curvature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The curvature term in the Hessian chain rule is Lipschitz using only
two derivatives of the solution and three derivatives of the fixed chart. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem operator_norm_le_of_inner_unit (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw

theorem chartCurvature_inner {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (chartCurvature u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [chartCurvature, inner_fderiv_gradient_at hL.contDiffAt,
    second_fderiv_linear_comp _ hG.contDiffAt]

theorem chartCurvature_difference {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply operator_norm_le_of_inner_unit _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, chartCurvature_inner hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))

attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions
attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions
omit [FiniteDimensional ℝ E] in
theorem third_fderiv_norm_le_iterated {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := second_fderiv_norm_le_iterated (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Error
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianCongruence_variation (J K A : E →L[ℝ] E) :
    ‖hessianCongruence J A - hessianCongruence K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : hessianCongruence J A - hessianCongruence K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalizedChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normalized globally smooth charts agreeing with the actual local IFT
chart near the closed unit ball, with image in any prescribed neighborhood. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this <;> linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Constants
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩

theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FlatJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Vanishing boundary values annihilate the tangential first and second jets
in actual flat coordinates, not merely in a supplied boundary chart model. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_boundary_first_jet_of_local_zero {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z)
    {v e : E} (hv : ‖v‖ = 1) (hvz : inner ℝ v z = 0) (he : inner ℝ v e = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero ell.hasStrictFDerivAt hell hu.hasFDerivAt _ he
  filter_upwards [hzero] with y hy hlevel
  exact hy (hlevel.trans hvz)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FixedChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform ellipticity in boundary coordinates is derived from the actual
inverse Jacobians. Only the original physical operator bounds are inputs. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem pullbackEllipticOperator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖pullbackEllipticOperator T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using hessianCongruence_norm T.adjoint A

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem pullbackEllipticOperator_variation (J K A B : E →L[ℝ] E) :
    ‖pullbackEllipticOperator J A - pullbackEllipticOperator K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : pullbackEllipticOperator J A - pullbackEllipticOperator K B =
      hessianCongruence J.adjoint (A-B) +
        (hessianCongruence J.adjoint B - hessianCongruence K.adjoint B) := by
    rw [hessianCongruence_sub]
    simp only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := hessianCongruence_norm J.adjoint (A-B)
  have h2 := hessianCongruence_variation J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- A fixed smooth coordinate change preserves the original Hölder
exponent and the linear size of the coefficient norm. -/
theorem pullback_coefficient_holder_on_unit_diameter
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖pullbackEllipticOperator (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖pullbackEllipticOperator (J x) (A (G x)) -
        pullbackEllipticOperator (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Curvature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.schauderCurvatureSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.schauderCurvatureSecondSpace
/-- The lower-order Hessian chart error is linear in the solution's
lower-jet bound; the chart constants are kept separate. -/
theorem chartCurvature_lipschitz_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith

theorem chartCurvature_norm_linear
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖chartCurvature u G z‖ ≤ L*N := by
  exact (hessian_linear_comp_norm _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Stability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative stability of the actual Newtonian solution and its first two derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem second_fderiv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Normalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positive definite real matrices admit the actual Euclidean linear normalization
used to freeze a uniformly elliptic operator. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder

theorem toEuclideanCLM_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  simp

theorem linearEllipticMatrix_toEuclideanCLM {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    linearEllipticMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A * A.transpose := by
  ext i j
  simp only [linearEllipticMatrix, toEuclideanCLM_single, Matrix.mul_apply, Matrix.transpose_apply]

theorem exists_elliptic_normalization {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ∀ x, ‖L x‖ ^ 2 = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) S) :=
    hSunit.map (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))
  obtain ⟨U, hU⟩ := hunit
  let L := ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin m)) U
  have hL : L.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
    exact hU
  have hsym : S.transpose = S := by
    have he : S.conjTranspose = S := hS.isHermitian
    simpa using he
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨L, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_toEuclideanCLM, hsym, hsq]
  · intro x
    change ‖L.toContinuousLinearMap x‖ ^ 2 = _
    rw [hL]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) S) = Matrix.toEuclideanCLM (𝕜 := ℝ) S
      rw [← map_star]
      congr 1
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      rw [hadj]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) S * Matrix.toEuclideanCLM (𝕜 := ℝ) S = _
      rw [← map_mul, hsq]
    simpa only [hcomp, RCLike.re_to_real] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).apply_norm_sq_eq_inner_adjoint_right x

theorem exists_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m), ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, hL, henergy⟩ := exists_elliptic_normalization A hA
  refine ⟨L, hL, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    have he := (henergy x).trans_le (hupper x)
    have hs := Real.sq_sqrt hΛ
    have hx : ‖L x‖ ≤ Real.sqrt Λ * ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg Λ) (norm_nonneg _))).mp
      nlinarith
    exact hx
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    have he := hlower (L.symm x)
    rw [← henergy, L.apply_symm_apply] at he
    have hs := Real.sq_sqrt hell.le
    have hsp : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
    have hx : Real.sqrt ell * ‖L.symm x‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hsp.le (norm_nonneg _)) (norm_nonneg _)).mp
      nlinarith
    change ‖L.symm x‖ ≤ _
    calc
      ‖L.symm x‖ ≤ ‖x‖ / Real.sqrt ell := (le_div_iff₀ hsp).mpr (by nlinarith)
      _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual cutoff equation has Hölder forcing using only C² regularity of the solution. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoff_hessian_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x v w =
      χ x * fderiv ℝ (fderiv ℝ u) x v w + cutoffCommutatorEntry χ u v w x := by
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  simp only [cutoffCommutatorEntry]
  ring

theorem nondivergence_cutoff {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => χ y * u y) x =
      χ x * nondivergenceOperator A u x +
        ∑ i, ∑ j, A x i j * cutoffCommutatorEntry χ u
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x := by
  unfold nondivergenceOperator
  simp_rw [cutoff_hessian_entry χ u hχ hu, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative Hölder bounds for localization; the coefficient seminorm shrinks under dilation. -/

noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoff_holder_product {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) {α H K M : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχh : ∀ x y, |χ x - χ y| ≤ K * ‖x - y‖ ^ α)
    (hgh : ∀ x y, ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α)
    (hgm : ∀ x, χ x ≠ 0 → ‖g x‖ ≤ M) :
    (∀ x, ‖χ x • g x‖ ≤ M) ∧
    (∀ x y, ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α) := by
  have hone (x) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hb (x y) (hx : χ x ≠ 0) :
      ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α := by
    have he : χ x • g x - χ y • g y =
        χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (H * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · exact mul_le_mul (hone y) (hgh x y) (norm_nonneg _) (by norm_num)
        · exact mul_le_mul (hχh x y) (hgm x hx) (norm_nonneg _)
            (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  constructor
  · intro x
    by_cases hx : χ x = 0
    · simpa only [hx, zero_smul, norm_zero] using hM
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hone x) (hgm x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul M)
  · intro x y
    by_cases hx : χ x = 0
    · by_cases hy : χ y = 0
      · simp only [hx, hy, zero_smul, sub_self, norm_zero]
        positivity
      · simpa only [norm_sub_rev] using hb y x hy
    · exact hb x y hx

theorem dilatedDifference_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x y : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x - dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y‖ ≤
      (‖f‖ * r ^ α) * ‖x - y‖ ^ α := by
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by
    rw [smul_sub]
    abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)] at h
  have he' : dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x -
      dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y =
      -(OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)) := by
    unfold dilatedDifference
    abel
  rw [he', norm_neg]
  exact h.trans_eq (by ring)

theorem dilatedDifference_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x‖ ≤ (‖f‖ * r ^ α) * ‖x‖ ^ α := by
  simpa only [dilatedDifference, smul_zero, add_zero, sub_self, sub_zero] using
    dilatedDifference_holder hr f x₀ x 0

theorem exists_localized_difference_holder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ), 0 ≤ r →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ ≤ C * ‖f‖ * r ^ α ∧
        (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨K, hK, hχsup, hχholder⟩ := compact_C1_holder (radialCutoff (E := E) 1)
    ((contDiff_radialCutoff 1).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (hasCompactSupport_radialCutoff zero_lt_one) hα hα1
  let C := (1 + K) * (1 + (2 : ℝ) ^ α)
  have hp : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hC₁ : (2 : ℝ) ^ α ≤ C := by dsimp [C] <;> nlinarith
  have hC₂ : 1 + K * (2 : ℝ) ^ α ≤ C := by dsimp [C] <;> nlinarith
  refine ⟨C, hC, ?_⟩
  intro f x₀ r hr
  let H := ‖f‖ * r ^ α
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg f) (Real.rpow_nonneg hr _)
  let g := dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r
  have hgm : ∀ x, radialCutoff 1 x ≠ 0 → ‖g x‖ ≤ H * (2 : ℝ) ^ α := by
    intro x hx
    have hx2 : ‖x‖ ≤ 2 := by
      by_contra hh
      exact hx (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
    exact (dilatedDifference_bound hr f x₀ x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx2 hα) hH)
  have hprod := cutoff_holder_product (radialCutoff (E := E) 1) g hH hK.le
    (mul_nonneg hH hp.le) (fun x => ⟨radialCutoff_nonneg 1 x, radialCutoff_le_one 1 x⟩)
    (by simpa only [Real.norm_eq_abs] using hχholder)
    (dilatedDifference_holder hr f x₀) hgm
  have hsup : ∀ x, ‖radialCutoff 1 x • g x‖ ≤ C * H := by
    intro x
    exact (hprod.1 x).trans (by nlinarith [mul_le_mul_of_nonneg_right hC₁ hH])
  have hholder : ∀ x y, ‖radialCutoff 1 x • g x - radialCutoff 1 y • g y‖ ≤
      (C * H) * (dist x y) ^ α := by
    intro x y
    rw [dist_eq_norm]
    apply (hprod.2 x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_right hC₂ hH]
  have hg : Continuous g := by
    exact continuous_const.sub (f.val.1.continuous.comp
      (continuous_const.add (continuous_const.smul continuous_id)))
  let b : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => radialCutoff 1 x • g x) ((contDiff_radialCutoff 1).continuous.smul hg) (C * H) hsup
  let B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hholder
  refine ⟨B, (fun x => rfl), ?_, ?_⟩
  · have hb : ‖b‖ ≤ C * H :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hC.le hH) hsup
    calc
      ‖B‖ ≤ max ‖b‖ (C * H) := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (mul_nonneg hC.le hH) hholder
      _ ≤ C * H := max_le hb le_rfl
      _ = _ := by dsimp [H] <;> ring
  · intro x hx
    change radialCutoff 1 x • g x = 0
    have hx2 : 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    rw [radialCutoff_zero zero_lt_one (by linarith), zero_smul]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem localization_norm_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (v w : F) :
    ‖a • v-b • w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a • v-b • w = a • (v-w)+(a-b) • w := by module
  rw [he]
  simpa only [norm_smul] using norm_add_le (a • (v-w)) ((a-b) • w)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationFirstSpace
theorem localization_norm_smulRight_sub (a b v w : E →L[ℝ] ℝ) :
    ‖a.smulRight v-b.smulRight w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a.smulRight v-b.smulRight w = a.smulRight (v-w)+(a-b).smulRight w := by
    ext x y
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (a.smulRight (v-w)) ((a-b).smulRight w)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationSecondSpace
theorem cutoff_hessian_bounds_on
    (η u : E → ℝ) (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    {S : Set E} {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hηb : C2JetHolderBoundsOn η S α A) (hub : C2JetHolderBoundsOn u S α B) :
    (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x‖ ≤ 4*A*B) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x-
        fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) y‖ ≤ 8*A*B*‖x-y‖^α) := by
  let F₁ x := η x • fderiv ℝ (fderiv ℝ u) x
  let F₂ x := u x • fderiv ℝ (fderiv ℝ η) x
  let F₃ x := (fderiv ℝ η x).smulRight (fderiv ℝ u x)
  let F₄ x := (fderiv ℝ u x).smulRight (fderiv ℝ η x)
  have he x : fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x =
      F₁ x + (F₂ x+F₃ x+F₄ x) :=
    OAI.Analysis.PDE.Nonlinear.cutoff_hessian η u hη hu x
  have hnorm x (hx : x ∈ S) :
      ‖F₁ x‖ ≤ A*B ∧ ‖F₂ x‖ ≤ A*B ∧ ‖F₃ x‖ ≤ A*B ∧ ‖F₄ x‖ ≤ A*B := by
    dsimp [F₁,F₂,F₃,F₄]
    simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    refine ⟨mul_le_mul (hηb.value x hx) (hub.second x hx) (norm_nonneg _) hA,
      ?_,mul_le_mul (hηb.first x hx) (hub.first x hx) (norm_nonneg _) hA,?_⟩
    · exact (mul_le_mul (hub.value x hx) (hηb.second x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
    · exact (mul_le_mul (hub.first x hx) (hηb.first x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
  have hdiff x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖F₁ x-F₁ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₂ x-F₂ y‖ ≤ 2*A*B*‖x-y‖^α ∧
      ‖F₃ x-F₃ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₄ x-F₄ y‖ ≤ 2*A*B*‖x-y‖^α := by
    have hd : 0 ≤ ‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [F₁]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.value x hx) (hub.second_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.value_sub x hx y hy) (hub.second y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · dsimp only [F₂]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.value x hx) (hηb.second_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.value_sub x hx y hy) (hηb.second y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.first x hx) (hub.first_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.first_sub x hx y hy) (hub.first y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.first x hx) (hηb.first_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.first_sub x hx y hy) (hηb.first y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
  constructor
  · intro x hx
    rw [he]
    have hn := hnorm x hx
    have ht := norm_add_le (F₁ x) (F₂ x+F₃ x+F₄ x)
    have ht' := norm_add_le (F₂ x+F₃ x) (F₄ x)
    have ht'' := norm_add_le (F₂ x) (F₃ x)
    linarith
  · intro x hx y hy
    rw [he,he]
    have hid : F₁ x+(F₂ x+F₃ x+F₄ x)-(F₁ y+(F₂ y+F₃ y+F₄ y)) =
        (F₁ x-F₁ y)+((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y)) := by abel
    rw [hid]
    have hn := hdiff x hx y hy
    have ht := norm_add_le (F₁ x-F₁ y) ((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y))
    have ht' := norm_add_le ((F₂ x-F₂ y)+(F₃ x-F₃ y)) (F₄ x-F₄ y)
    have ht'' := norm_add_le (F₂ x-F₂ y) (F₃ x-F₃ y)
    linarith

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationCurvature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart estimate on any bounded convex set. `D` records only the
fixed conversion from Lipschitz differences to exponent `α`. -/
theorem chart_hessian_holder_bounded
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature u G y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature u G x-OAI.Analysis.PDE.Elliptic.chartCurvature u G y) := by abel
    rw [hid]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Shift both points by the same lattice element before using a local
Hölder estimate. Independently reducing the two points to a cell would
not preserve their distance and would be insufficient at cell faces. -/
theorem lattice_holder_of_thickened_cell {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, LatticePeriodic e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = latticeRepresentative e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← lattice_translate_eq]
      simp only [l, latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ latticeSublevelCell e b K r := by
      rw [hrep]
      exact latticeRepresentative_mem_sublevelCell e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [lattice_translate_eq, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [lattice_translate_eq, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJetBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C¹ map has a finite Hölder bound of every exponent at most one on
each compact set, without assuming the compact set is convex. -/
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.chartJetsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.chartJetsFirstSpace
theorem exists_smooth_jet_holder_bounds
    (η : E → ℝ) (hη : ContDiff ℝ 3 η) {S : Set E} (hS : IsCompact S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ C2JetHolderBoundsOn η S α A := by
  obtain ⟨A₀,hA₀,ha₀,hh₀⟩ := smooth_jet_compact_holder_bound η (hη.of_le (by norm_num)) hS hα hα1
  have hD : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨A₁,hA₁,ha₁,hh₁⟩ := smooth_jet_compact_holder_bound (fderiv ℝ η)
    (hD.of_le (by norm_num)) hS hα hα1
  obtain ⟨A₂,hA₂,ha₂,hh₂⟩ := smooth_jet_compact_holder_bound (fderiv ℝ (fderiv ℝ η))
    (hD.fderiv_right (by norm_num)) hS hα hα1
  refine ⟨A₀+A₁+A₂,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ (ha₀ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₁ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₂ x hx).trans (by linarith)
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₀
    exact (hh₀ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₁
    exact (hh₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₂
    exact (hh₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))

theorem le_bounded_rpow {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- Uniform first-derivative control for a composition. -/
theorem chart_first_derivative_bound {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

theorem chartJetConstant_pos {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < chartJetConstant L D α := by unfold chartJetConstant; positivity

/-- Analytic chart estimate before any closed-domain jet is supplied. -/
theorem chart_jet_holder_bounds_explicit
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (chartJetConstant L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T] <;> positivity
  have hH : 0 ≤ H := by dsimp [H] <;> positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B] <;> positivity
  have hb₀ : 1 ≤ B := by dsimp [B] <;> nlinarith
  have hb₁ : L ≤ B := by dsimp [B] <;> nlinarith
  have hb₂ : T ≤ B := by dsimp [B] <;> nlinarith
  have hbH : H ≤ B := by dsimp [B] <;> nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B] <;> nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B] <;> nlinarith
  obtain ⟨hvn,hvh⟩ := chart_hessian_holder_bounded hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    chart_first_derivative_bound hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))

/-- A fixed C³ chart sends exact closed-domain jets to bounded local
Hölder jets. The constant is chosen before the solution or its norm. -/
theorem exists_chart_jet_holder_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L] <;> linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨chartJetConstant L D α,chartJetConstant_pos hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply chart_jet_holder_bounds_explicit hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  · intro x hx
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hu,← hU₂ ⟨G x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_SchauderReturnAnalytic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.returnFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.returnFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.returnChartSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.returnChartSecondSpace
/-- Curvature variation uses convexity separately in physical and chart
coordinates, not convexity of the physical domain being estimated. -/
theorem chartCurvature_lipschitz_between_sets
    {w : E → ℝ} {P : E → E} {D S : Set E} {L M : ℝ}
    (hw : ContDiff ℝ 2 w) (hP : ContDiff ℝ 3 P)
    (hD : Convex ℝ D) (hS : Convex ℝ S) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hw1 : ∀ z ∈ S, ‖fderiv ℝ w z‖ ≤ M)
    (hw2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hP1 : ∀ z ∈ D, ‖fderiv ℝ P z‖ ≤ L)
    (hP2 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 2 P z‖ ≤ L)
    (hP3 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 3 P z‖ ≤ L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hPx : P x ∈ S) (hPy : P y ∈ S) :
    ‖OAI.Analysis.PDE.Elliptic.chartCurvature w P x-OAI.Analysis.PDE.Elliptic.chartCurvature w P y‖ ≤ (L^2+L)*M*‖x-y‖ := by
  have hPxPy : ‖P x-P y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable (by norm_num) z) hP1 hD hy hx
  have ha0 : ‖fderiv ℝ w (P x)-fderiv ℝ w (P y)‖ ≤ M*‖P x-P y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      hw2 hS hPy hPx
  have ha : ‖fderiv ℝ w (P x)-fderiv ℝ w (P y)‖ ≤ M*L*‖x-y‖ :=
    ha0.trans ((mul_le_mul_of_nonneg_left hPxPy hM).trans_eq (by ring))
  have hD2P : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ P)) :=
    (hP.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hb : ‖fderiv ℝ (fderiv ℝ P) x-fderiv ℝ (fderiv ℝ P) y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hD2P.differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.third_fderiv_norm_le_iterated z).trans (hP3 z hz)) hD hy hx
  apply (OAI.Analysis.PDE.Elliptic.chartCurvature_difference (hP.of_le (by norm_num)) w x y).trans
  have h1 := mul_le_mul ha ((OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated x).trans (hP2 x hx))
    (norm_nonneg _) (show 0 ≤ M*L*‖x-y‖ by positivity)
  have h2 := mul_le_mul (hw1 (P y) hPy) hb (norm_nonneg _) hM
  nlinarith

/-- Hessian chain-rule bounds on an arbitrary subset of a compact chart
region. Solution derivatives are used only on the convex chart image set. -/
theorem chart_hessian_holder_between_sets
    {w : E → ℝ} {P : E → E} {D S T : Set E} {L M d α : ℝ}
    (hw : ContDiff ℝ 2 w) (hP : ContDiff ℝ 3 P)
    (hD : Convex ℝ D) (hS : Convex ℝ S) (hTD : T ⊆ D) (hPS : MapsTo P T S)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ D, ∀ y ∈ D, ‖x-y‖ ≤ d*‖x-y‖^α)
    (hw1 : ∀ z ∈ S, ‖fderiv ℝ w z‖ ≤ M)
    (hw2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hwα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ w) x-fderiv ℝ (fderiv ℝ w) y‖ ≤ M*‖x-y‖^α)
    (hP1 : ∀ z ∈ D, ‖fderiv ℝ P z‖ ≤ L)
    (hP2 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 2 P z‖ ≤ L)
    (hP3 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 3 P z‖ ≤ L) :
    (∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) x‖ ≤ (L^2+L)*M) ∧
    (∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*d)*M*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ P x).adjoint
  let A := fderiv ℝ (gradient w)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (P x))
  have hwc : ContDiff ℝ 2 (fun z ↦ w (P z)) := hw.comp (hP.of_le (by norm_num))
  have hAn x (hx : x ∈ S) : ‖A x‖ ≤ M := by
    dsimp [A]
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hw]
    exact hw2 x hx
  have hAh x (hx : x ∈ S) y (hy : y ∈ S) : ‖A x-A y‖ ≤ M*‖x-y‖^α := by
    dsimp [A]
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hw]
    exact hwα x hx y hy
  have hJn x (hx : x ∈ D) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hP1 x hx
  have hJh x (hx : x ∈ D) y (hy : y ∈ D) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ P x).adjoint-(fderiv ℝ P y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hP.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hP2 z hz)) hD hy hx
  have hPh x (hx : x ∈ D) y (hy : y ∈ D) : ‖P x-P y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable (by norm_num) z) hP1 hD hy hx
  have hBn x (hx : x ∈ T) : ‖B x‖ ≤ L^2*M := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x (hTD hx)])
      (hAn (P x) (hPS hx)) (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ T) y (hy : y ∈ T) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*d)*M*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*d*‖x-y‖^α :=
      (hJh x (hTD hx) y (hTD hy)).trans
        ((mul_le_mul_of_nonneg_left (hscale x (hTD hx) y (hTD hy)) hL).trans_eq (by ring))
    have hAxy : ‖A (P x)-A (P y)‖ ≤ M*L^α*‖x-y‖^α := by
      calc
        _ ≤ M*‖P x-P y‖^α := hAh (P x) (hPS hx) (P y) (hPS hy)
        _ ≤ M*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hPh x (hTD hx) y (hTD hy)) hα) hM
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (P x)-A (P y)‖ + ‖J x-J y‖*‖A (P y)‖*‖J x‖ +
          ‖J y‖*‖A (P y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(M*L^α*‖x-y‖^α) + (L*d*‖x-y‖^α)*M*L + L*M*(L*d*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x (hTD hx) | exact hJn y (hTD hy) |
          exact hAn (P y) (hPS hy)
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun z ↦ w (P z))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature w P x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hw.contDiffAt (hP.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hwc,he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hP.of_le (by norm_num)).contDiffAt hM
      (hw1 (P x) (hPS hx)) (hP2 x (hTD hx))
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hwc,he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature w P x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature w P y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature w P x-OAI.Analysis.PDE.Elliptic.chartCurvature w P y) := by abel
    rw [hid]
    have hc := chartCurvature_lipschitz_between_sets hw hP hD hS hL hM hw1 hw2
      hP1 hP2 hP3 (hTD hx) (hTD hy) (hPS hx) (hPS hy)
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x (hTD hx) y (hTD hy))
      (show 0 ≤ (L^2+L)*M by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_SchauderReturnBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.returnBoundsFirstSpace
omit [FiniteDimensional ℝ E] in
theorem SchauderJetBoundsOn.congr_germ
    {f g : E → ℝ} {S : Set E} {α M : ℝ} (hf : SchauderJetBoundsOn f S α M)
    (hfg : ∀ x ∈ S, f =ᶠ[𝓝 x] g) : SchauderJetBoundsOn g S α M := by
  constructor
  · intro x hx
    rw [← (hfg x hx).eq_of_nhds]
    exact hf.value x hx
  · intro x hx
    rw [← (hfg x hx).fderiv_eq (𝕜 := ℝ)]
    exact hf.first x hx
  · intro x hx
    rw [← ((hfg x hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hf.second x hx
  · intro x hx y hy
    rw [← ((hfg x hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),
      ← ((hfg y hy).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hf.second_holder x hx y hy

/-- Pulling four local jet bounds through a fixed inverse chart costs a
single fixed constant. T need not be convex or have interior. -/
theorem exists_schauder_composition_bound
    (P : E → E) (hP : ContDiff ℝ 3 P) {D S T : Set E}
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : E → ℝ, ContDiff ℝ 2 w → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn w S α M →
      SchauderJetBoundsOn (fun z ↦ w (P z)) T α (C*M) := by
  have hDP : ContDiff ℝ 2 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hDc.exists_bound_of_continuousOn hDP.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hDc.exists_bound_of_continuousOn
    (hP.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hDc.exists_bound_of_continuousOn
    (hP.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hP1 x (hx : x ∈ D) : ‖fderiv ℝ P x‖ ≤ L := (hL₁ x hx).trans (by
    dsimp [L] <;> linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hP2 x (hx : x ∈ D) : ‖iteratedFDeriv ℝ 2 P x‖ ≤ L := (hL₂ x hx).trans (by
    dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hP3 x (hx : x ∈ D) : ‖iteratedFDeriv ℝ 3 P x‖ ≤ L := (hL₃ x hx).trans (by
    dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hDc.exists_bound_of_continuousOn continuous_id.continuousOn
  let d := 1+2*max R 0
  have hd : 0 ≤ d := by dsimp [d] <;> positivity
  have hscale x (hx : x ∈ D) y (hy : y ∈ D) : ‖x-y‖ ≤ d*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  let A := L^2+L
  let B := L^2*L^α+(3*L^2+L)*d
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hB : 0 ≤ B := by dsimp [B] <;> positivity
  let C := 1+L+A+B
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hc0 : 1 ≤ C := by dsimp [C] <;> linarith
  have hc1 : L ≤ C := by dsimp [C] <;> linarith
  have hc2 : A ≤ C := by dsimp [C] <;> linarith
  have hcH : B ≤ C := by dsimp [C] <;> linarith
  refine ⟨C,hC,?_⟩
  intro w hw M hM hb
  obtain ⟨hwn,hwh⟩ := chart_hessian_holder_between_sets hw hP hDv hSv hTD hPS
    hL hM hd hα hscale hb.first hb.second hb.second_holder hP1 hP2 hP3
  constructor
  · intro x hx
    apply (hb.value (P x) (hPS hx)).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc0 hM
  · intro x hx
    exact (chart_first_derivative_bound hw hP hM (hb.first (P x) (hPS hx))
      (hP1 x (hTD hx))).trans (mul_le_mul_of_nonneg_right hc1 hM)
  · intro x hx
    exact (hwn x hx).trans (mul_le_mul_of_nonneg_right hc2 hM)
  · intro x hx y hy
    exact (hwh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcH hM) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ConvexExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Norm-preserving Hölder extension from a closed convex half-chart.
The nonexpansive retraction is constructed from the Hilbert projection
theorem, so the extension applies equally to scalar and matrix fields. -/

noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_nonexpansive_convex_retraction {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : E → K, LipschitzWith 1 p ∧ ∀ x : K, p x = x := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hchar (x : E) : ∀ y ∈ K, inner ℝ (x-p x) (y-p x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hp x)).mp (hmin x)
  have hdist (x y : E) : ‖p x-p y‖ ≤ ‖x-y‖ := by
    let d := p x-p y
    have hx := hchar x (p y) (hp y)
    have hy := hchar y (p x) (hp x)
    have hx' : 0 ≤ inner ℝ (x-p x) d := by
      have hd : p y-p x = -d := by dsimp only [d]; abel
      rw [hd, inner_neg_right] at hx
      linarith
    have hy' : inner ℝ (y-p y) d ≤ 0 := hy
    have hid : (x-p x)-(y-p y) = (x-y)-d := by dsimp only [d]; abel
    have hh : ‖d‖^2 ≤ inner ℝ (x-y) d := by
      have hh : 0 ≤ inner ℝ ((x-p x)-(y-p y)) d := by
        rw [inner_sub_left]
        linarith
      rw [hid, inner_sub_left, real_inner_self_eq_norm_sq] at hh
      linarith
    have hCS := real_inner_le_norm (x-y) d
    by_cases hd : ‖d‖ = 0
    · simpa only [d, hd] using norm_nonneg (x-y)
    · have hdp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      apply (mul_le_mul_iff_right₀ hdp).mp
      nlinarith
  have hfix (x : K) : p x = (x : E) := by
    have h := hchar x x x.property
    rw [real_inner_self_eq_norm_sq] at h
    have hn : ‖(x:E)-p x‖ = 0 := by nlinarith [norm_nonneg ((x:E)-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  refine ⟨fun x => ⟨p x, hp x⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hdist x y
  · intro x
    exact Subtype.ext (hfix x)

/-- Any bounded C^α field on a nonempty complete convex Hilbert subset
has a global C^α extension with no increase in the Hölder norm. -/
theorem exists_convex_holder_extension {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K F α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x) ∧ ‖g‖ ≤ ‖f‖ := by
  obtain ⟨p, hp, hfix⟩ := exists_nonexpansive_convex_retraction hne hc hconv
  let v : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hp.continuous)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (p x))
  have hv : ∀ x y, ‖v x-v y‖ ≤ ‖f‖*(dist x y)^α := by
    intro x y
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (p x) (p y)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.rpow_le_rpow dist_nonneg (by simpa using hp.dist_le_mul x y) hα
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hv, ?_, ?_⟩
  · intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x
    rw [hfix]
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg f) hv).trans
    apply max_le
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _
    · exact le_rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Closed half-chart geometry and extension of the actual interior equation.
No equation on the flat boundary is assumed. -/

noncomputable section
open Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {m : ℕ}

theorem isCompact_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (closedCoordinateHalfPatch k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le continuous_const (by fun_prop))

theorem convex_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : Convex ℝ (closedCoordinateHalfPatch k x₀ ρ) := by
  apply (convex_closedBall x₀ ρ).inter
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x k + b * y k
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient bound for a fixed smooth chart is chosen before the
coefficient field. In particular it requires only its Hölder norm, not
derivatives or smoothness of the field. -/
theorem exists_chart_coefficient_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)) -
          pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C] <;> nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Drift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ellipticTrace_linear_chart (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    ellipticTrace A (fun y => L (P y)) x = L (chartDrift A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [chartDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hLP, second_fderiv_linear_comp L hP]

/-- The transformed nondivergence equation has a genuine first-order
drift whose coefficients involve no derivatives of the original A. -/
theorem ellipticTrace_inverse_chart_with_drift
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = ellipticTrace A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (inverseChartDrift A G P y) := by
  rw [ellipticTrace_inverse_pullback A hP hG hu hinv,
    ellipticTrace_linear_chart _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, inverseChartDrift]
  have hJ := inverse_jacobian_of_local_right_inverse hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Trace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem secondTrace_norm (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖secondTrace D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp <;> ring

theorem secondTrace_sub (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    secondTrace D A - secondTrace H B = secondTrace D (A-B) + secondTrace (D-H) B := by
  simp only [secondTrace, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

theorem secondTrace_variation (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖secondTrace D A - secondTrace H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [secondTrace_sub]
  exact (norm_add_le _ _).trans (add_le_add (secondTrace_norm _ _) (secondTrace_norm _ _))

theorem composed_secondTrace_variation
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (secondTrace D A) - K (secondTrace H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (secondTrace D A) - K (secondTrace H B) =
      J (secondTrace D A - secondTrace H B) + (J-K) (secondTrace H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_variation D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm H B) (norm_nonneg _))

/-- A quantitative C^α bound for the first-order chart drift, using
only C^α control of the principal coefficient and Lipschitz fixed tensors. -/
theorem secondTrace_holder_bound
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (secondTrace (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (secondTrace (D x) (A x)) - J y (secondTrace (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        composed_secondTrace_variation _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_DriftHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.driftHolderSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.driftHolderSecondSpace
/-- The first-order term created by flattening a smooth boundary has a
uniform C^α bound linear in the original C^α coefficient norm. No
derivatives of the coefficient enter the bound. -/
theorem exists_inverseChartDrift_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖inverseChartDrift A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖inverseChartDrift A G P x - inverseChartDrift A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C] <;> nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C] <;> linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := secondTrace_holder_bound J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (secondTrace (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (secondTrace (H x) (B x)) - J y (secondTrace (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DirichletChartHolderFields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Norm and difference bounds on a closed convex patch give an actual
global Hölder field agreeing there, with no extra extension hypothesis. -/
theorem exists_convex_holder_extension_of_bounds {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) (f : K → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ M := by
  let v : K →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  obtain ⟨g, hg, hgn⟩ := exists_convex_holder_extension hne hc hconv hα U
  refine ⟨g, hg, hgn.trans ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
  exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl

variable [FiniteDimensional ℝ E]

theorem continuous_inverseChartDrift
    {A : E → E →L[ℝ] E} (hA : Continuous A)
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P) :
    Continuous (inverseChartDrift A G P) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp hG.continuous
  have hH : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    ((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  have hB : Continuous (fun x => pullbackEllipticOperator (J x) (A (G x))) := by
    exact hJ.clm_comp ((hA.comp hG.continuous).clm_comp
      (ContinuousLinearMap.adjoint.continuous.comp hJ))
  unfold inverseChartDrift chartDrift
  apply hJ.clm_apply
  apply continuous_finsetSum
  intro i _
  exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const

/-- Fixed charts yield uniformly bounded global Hölder representatives
for the transformed principal coefficient and the actual first-order
drift. No derivatives or off-patch bounds of A enter the constant. -/
theorem exists_chart_holder_fields
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ A : E → E →L[ℝ] E, Continuous A → ∀ N : ℝ, 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α),
        ‖B‖ ≤ C*N ∧ ‖b‖ ≤ C*N ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = inverseChartDrift A G P x) := by
  obtain ⟨C₁, hC₁, hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂, hC₂, hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A hA N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hprincipal A N hN hAn hAh
  obtain ⟨hbn, hbh⟩ := hdrift A N hN hAn hAh
  let B₀ := fun x => pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
  have hJ : Continuous (fun x => fderiv ℝ P (G x)) :=
    (hP.continuous_fderiv (by norm_num)).comp hG.continuous
  have hB₀ : Continuous B₀ := hJ.clm_comp ((hA.comp hG.continuous).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp hJ))
  obtain ⟨B, hB, hBn'⟩ := exists_convex_holder_extension_of_bounds hne hS.isComplete hSc
    hα (mul_nonneg hC₁.le hN) (fun x : S => B₀ x) (hB₀.comp continuous_subtype_val)
    (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨b, hb, hbn'⟩ := exists_convex_holder_extension_of_bounds hne hS.isComplete hSc
    hα (mul_nonneg hC₂.le hN) (fun x : S => inverseChartDrift A G P x)
    ((continuous_inverseChartDrift hA hG hP).comp continuous_subtype_val)
    (fun x => hbn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hbh x x.property y y.property)
  exact ⟨B, b, hBn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN),
    hbn'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN),
    fun x hx => hB ⟨x, hx⟩, fun x hx => hb ⟨x, hx⟩⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_Matrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The real coordinate matrix represents exactly the same elliptic operator. -/

noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

theorem trace_comp_eq_coordinate_contraction
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A G : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (A.comp G).toLinearMap =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (G (b i)) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (G (b i))) = _
  have hs : inner ℝ (A (b i)) (G (b i)) = inner ℝ (b i) (A (G (b i))) :=
    hA (b i) (G (b i))
  rw [← hs]
  have hh := b.sum_inner_mul_inner (A (b i)) (G (b i))
  simpa only [real_inner_comm (b _) (G (b i))] using hh.symm

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_EuclideanCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem euclideanCoefficientMatrix_eq_toMatrix (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    euclideanCoefficientMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  exact hA _ _

theorem euclideanCoefficientMatrix_posDef (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) :
    (euclideanCoefficientMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps : (euclideanCoefficientMatrix A).PosSemidef := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hn⟩
  apply hps.posDef_iff_isUnit.mpr
  rw [euclideanCoefficientMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp

theorem ellipticTrace_eq_nondivergenceOperator
    (A : E → E →L[ℝ] E) (u : E → ℝ) (hu : ContDiff ℝ 2 u) (x : E)
    (hA : (A x).toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace A u x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (A y)) u x := by
  rw [OAI.Analysis.PDE.Elliptic.ellipticTrace, OAI.Analysis.PDE.Nonlinear.trace_comp_eq_coordinate_contraction
    (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold nondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hu]
  rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_EuclideanCoefficientHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.euclideanHolderMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.euclideanHolderMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.euclideanHolderMatrixMapGroup
theorem norm_euclideanCoefficientMatrixCLM_le : ‖(euclideanCoefficientMatrixCLM (m := m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖euclideanCoefficientMatrix A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_euclideanCoefficientMatrix_le A

theorem norm_euclideanCoefficientHolder_le {α : ℝ} (B : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E) α) :
    ‖OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM euclideanCoefficientMatrixCLM B‖ ≤ ‖B‖ := by
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le euclideanCoefficientMatrixCLM B).trans
    ((mul_le_mul_of_nonneg_right norm_euclideanCoefficientMatrixCLM_le (norm_nonneg B)).trans_eq (one_mul _))

/-- Actual matrix and vector fields usable by the flat-boundary theorem,
with a common bound chosen before the physical coefficient field. -/
theorem exists_chart_matrix_holder_fields
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ A : E → E →L[ℝ] E, Continuous A → ∀ N : ℝ, 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α),
        ‖B‖ ≤ C*N ∧ ‖b‖ ≤ C*N ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = euclideanCoefficientMatrix
          (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)))) ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) := by
  obtain ⟨C, hC, hfields⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_holder_fields G P hG hP hne hS hSc hdiam hα hα1
  refine ⟨C, hC, ?_⟩
  intro A hA N hN hAn hAh
  obtain ⟨B, b, hBn, hbn, hB, hb⟩ := hfields A hA N hN hAn hAh
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM euclideanCoefficientMatrixCLM B, b,
    (norm_euclideanCoefficientHolder_le B).trans hBn, hbn, ?_, hb⟩
  intro x hx
  change euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) = _
  rw [hB x hx]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_EuclideanChartEquation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem toEuclideanCLM_euclideanCoefficientMatrix (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanCoefficientMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hrepr := A.toLinearMap.toMatrix_mulVec_repr b b x
  have hmul : (euclideanCoefficientMatrix A).mulVec (x : Fin m → ℝ) = (A x : Fin m → ℝ) := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact hrepr
  ext i
  exact (congrFun (Matrix.ofLp_toEuclideanCLM (euclideanCoefficientMatrix A) x) i).trans
    (congrFun hmul i)

/-- Symmetry is preserved by the actual Jacobian congruence. -/
theorem pullback_coefficient_isSymmetric (J A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _

/-- The equation after flattening a curved boundary, with the principal
coefficient and drift replaced by their constructed Hölder representatives. -/
theorem chart_nondivergence_equation {α : ℝ}
    (A : E → E →L[ℝ] E) (G P : E → E) (u : E → ℝ)
    (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 1 P) (hu : ContDiff ℝ 2 u)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x : E) (hA : (A (G x)).toLinearMap.IsSymmetric)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = euclideanCoefficientMatrix
      (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))))
    (hb : OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) (fun y => u (G y)) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (G x) +
        fderiv ℝ (fun y => u (G y)) x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x) := by
  let C := fun y => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))
  have hs : (C x).toLinearMap.IsSymmetric := pullback_coefficient_isSymmetric _ _ hA
  have he := ellipticTrace_eq_nondivergenceOperator C (fun y => u (G y)) (hu.comp hG) x hs
  have hc : nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) (fun y => u (G y)) x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (C y)) (fun y => u (G y)) x := by
    simp only [nondivergenceOperator, hB, C]
  rw [hc, ← he, hb]
  exact OAI.Analysis.PDE.Elliptic.ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable one_ne_zero (G x)) hG.contDiffAt hu.contDiffAt hinv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DirichletChartEllipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Quantitative ellipticity under a fixed chart. Both Jacobians enter
only through their uniform norm bounds. -/
theorem pullbackEllipticOperator_uniform_bounds (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (pullbackEllipticOperator J A v) ∧
      inner ℝ v (pullbackEllipticOperator J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [pullbackEllipticOperator_form]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_ChartData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem coordinate_half_patch_diameter (k : Fin m) :
    ∀ x ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : E) (1/2),
      ∀ y ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : E) (1/2), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
  have hy' : ‖y‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.1
  exact (norm_sub_le x y).trans (by linarith)

theorem chart_matrix_ellipticity (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    (hA : A.toLinearMap.IsSymmetric) {C ell Λ : ℝ}
    (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) :
    (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef ∧
      (∀ v : E, (ell / C^2) * ‖v‖^2 ≤ inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v)) ∧
      (∀ v : E, inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v) ≤
          (Λ * C^2) * ‖v‖^2) := by
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric J A hA
  have hb := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_uniform_bounds J D A hinv hC hJ hD hell.le hΛ hlo hhi
  have hp : (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ hs
    intro v hv
    rw [real_inner_comm]
    exact (mul_pos (div_pos hell (sq_pos_of_pos hC))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hb v).1
  refine ⟨hp, ?_, ?_⟩
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).1
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).2

theorem SchauderJetBoundsOn.mono_bound {u : E → ℝ} {S : Set E} {α M N : ℝ}
    (h : SchauderJetBoundsOn u S α M) (hMN : M ≤ N) :
    SchauderJetBoundsOn u S α N := by
  refine ⟨fun x hx => (h.value x hx).trans hMN,
    fun x hx => (h.first x hx).trans hMN,
    fun x hx => (h.second x hx).trans hMN, ?_⟩
  intro x hx y hy
  exact (h.second_holder x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ChartForcing
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

theorem continuous_of_positive_holder_bound
    {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} {α B : ℝ}
    (hα : 0 < α) (hh : ∀ x y, |g x - g y| ≤ B * dist x y ^ α) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun y : X ↦ B * dist y x ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : X ↦ B * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  filter_upwards [ht (gt_mem_nhds hε)] with y hy
  have hd : dist (g y) (g x) ≤ B * dist y x ^ α := by
    simpa only [Real.dist_eq] using hh y x
  exact hd.trans_lt hy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A fixed C¹ chart has a genuine Lipschitz constant on a compact convex
patch, obtained from the maximum of the norm of its derivative. -/
theorem exists_compact_convex_chart_bound
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ∀ y ∈ S, dist (G x) (G y) ≤ L * dist x y := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro x hx y hy
  have hder z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ |M| + 1 :=
    (hM z hz).trans ((le_abs_self M).trans (by linarith))
  simpa only [dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hder hSc hy hx

/-- Raw forcing needs bounds only on the physical set K. The global Hölder
extension of its pullback is constructed, and its constant is chosen before
K, the forcing, and its norm bound. -/
theorem exists_chart_raw_forcing_extension
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set E, MapsTo G S K →
      ∀ B : ℝ, 0 ≤ B → ∀ g : E → ℝ,
      (∀ x ∈ K, |g x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ B * dist x y ^ α) →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = g (G x)) ∧ ‖F‖ ≤ C * B := by
  obtain ⟨L, hL, hLb⟩ := exists_compact_convex_chart_bound G hG hS hSc
  let C := 1 + L ^ α
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have := Real.rpow_nonneg hL.le α
    linarith
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro K hGK B hB g hgn hgh
  let f : S → ℝ := fun x ↦ g (G x)
  have hfn (x : S) : ‖f x‖ ≤ C * B := by
    change |g (G x)| ≤ C * B
    exact (hgn (G x) (hGK x.property)).trans (by nlinarith)
  have hfh (x y : S) : |f x - f y| ≤ (C * B) * dist x y ^ α := by
    calc
      |f x - f y| ≤ B * dist (G x) (G y) ^ α := hgh _ (hGK x.property) _ (hGK y.property)
      _ ≤ B * (L * dist (x : E) (y : E)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hLb x x.property y y.property) hα.le) hB
      _ = (L ^ α * B) * dist x y ^ α := by
        rw [Real.mul_rpow hL.le dist_nonneg]
        simp only [Subtype.dist_eq]
        ring
      _ ≤ (C * B) * dist x y ^ α := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg α)
        exact mul_le_mul_of_nonneg_right (by dsimp [C] <;> linarith) hB
  obtain ⟨F, hF, hFn⟩ := OAI.Analysis.PDE.Elliptic.exists_convex_holder_extension_of_bounds
    hne hS.isComplete hSc hα.le (mul_nonneg (zero_le_one.trans hC1) hB)
    f (continuous_of_positive_holder_bound hα hfh) hfn
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using hfh x y)
  exact ⟨F, fun x hx ↦ hF ⟨x, hx⟩, hFn⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- The separated-support Hölder extension estimate restricted to an
arbitrary set, notably a closed halfspace. No off-set bound is needed. -/
theorem holder_on_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (T : Set E) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x ∈ T, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x ∈ T, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ T ∩ closedBall x₀ R, ∀ y ∈ T ∩ closedBall x₀ R,
      ‖f x-f y‖ ≤ C*‖x-y‖^α) :
    ∀ x ∈ T, ∀ y ∈ T,
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
  have hgap : 0 < (R-r)^α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C+2*M/(R-r)^α := by positivity
  have hout (x y : E) (hxT : x ∈ T) (hyT : y ∈ T) (hx : x ∉ closedBall x₀ R) :
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
    have hxr : x ∉ closedBall x₀ r := fun h ↦ hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxT hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R-r ≤ ‖x-y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx',ht,hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2*M ≤ (2*M/(R-r)^α)*‖x-y‖^α := by
        calc
          _ = (2*M/(R-r)^α)*(R-r)^α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub,norm_neg]
      calc
        ‖f y‖ ≤ M := hb y hyT
        _ ≤ 2*M := by linarith only [hM]
        _ ≤ (2*M/(R-r)^α)*‖x-y‖^α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hyT hy,sub_zero,norm_zero]
      positivity
  intro x hxT y hyT
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x ⟨hxT,hx⟩ y ⟨hyT,hy⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hyT hxT hy
  · exact hout x y hxT hyT hx

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Reflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reflection and the zero-trace Hölder extension at a flat boundary. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem inner_normalReflection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalReflection e x) = -inner ℝ e x := by
  rw [normalReflection_apply e x he, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

omit [FiniteDimensional ℝ E] in
theorem normalReflection_eq_self (e x : E) (he : ‖e‖ = 1)
    (hx : inner ℝ e x = 0) : normalReflection e x = x := by
  simp [normalReflection_apply e x he, hx]

omit [FiniteDimensional ℝ E] in
theorem inner_normalProjection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalProjection e x) = 0 := by
  simp [normalProjection, inner_sub_right, inner_smul_right, he]

omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalProjection (e x : E) (he : ‖e‖ = 1) :
    ‖x - normalProjection e x‖ = |inner ℝ e x| := by
  simp [normalProjection, norm_smul, he, Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem halfspace_value_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (_ : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : E) (hx : 0 ≤ inner ℝ e x) : |f x| ≤ H * |inner ℝ e x| ^ α := by
  have hz := inner_normalProjection e x he
  simpa only [hzero _ hz, sub_zero, norm_sub_normalProjection e x he] using
    hHolder x hx (normalProjection e x) hz.ge

omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_abs_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    |oddNormalExtension e f x| ≤ H * |inner ℝ e x| ^ α := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simpa only [oddNormalExtension, ite_eq_left hx] using halfspace_value_le_height e he f hH hzero hHolder x hx
  · have hr : 0 ≤ inner ℝ e (normalReflection e x) := by
      rw [inner_normalReflection e x he]
      linarith
    simpa only [oddNormalExtension, ite_eq_right hx, abs_neg, inner_normalReflection e x he] using
      halfspace_value_le_height e he f hH hzero hHolder (normalReflection e x) hr

omit [FiniteDimensional ℝ E] in
theorem opposite_heights_le_dist (e : E) (he : ‖e‖ = 1) (x y : E)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    |inner ℝ e x| ≤ ‖x - y‖ ∧ |inner ℝ e y| ≤ ‖x - y‖ := by
  have h := abs_real_inner_le_norm e (x - y)
  rw [he, one_mul, inner_sub_right, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))] at h
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |oddNormalExtension e f x - oddNormalExtension e f y| ≤ 2 * H * ‖x - y‖ ^ α := by
  have hcross (a b : E) (ha : 0 ≤ inner ℝ e a) (hb : inner ℝ e b ≤ 0) :
      |oddNormalExtension e f a - oddNormalExtension e f b| ≤ 2 * H * ‖a - b‖ ^ α := by
    obtain ⟨hax, hbx⟩ := opposite_heights_le_dist e he a b ha hb
    have ha' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hax hα) hH)
    have hb' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hbx hα) hH)
    have ht := abs_sub (oddNormalExtension e f a) (oddNormalExtension e f b)
    linarith
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp only [oddNormalExtension, ite_eq_left hx, ite_eq_left hy]
    exact (hHolder x hx y hy).trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
  · exact hcross x y hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [abs_sub_comm, norm_sub_rev] using hcross y x hy (le_of_lt (lt_of_not_ge hx))
  · have hrx : 0 ≤ inner ℝ e (normalReflection e x) := by rw [inner_normalReflection e x he]; linarith
    have hry : 0 ≤ inner ℝ e (normalReflection e y) := by rw [inner_normalReflection e y he]; linarith
    have hh := hHolder (normalReflection e x) hrx (normalReflection e y) hry
    rw [← map_sub, (normalReflection e).norm_map] at hh
    simp only [oddNormalExtension, ite_eq_right hx, ite_eq_right hy, neg_sub_neg, abs_sub_comm]
    exact hh.trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Compact support is preserved by flat odd reflection. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_oddNormalExtension (e : E) (u : E → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (oddNormalExtension e u) := by
  have hr : HasCompactSupport (u ∘ normalReflection e) := hu.comp_homeomorph (normalReflection e).toHomeomorph
  apply HasCompactSupport.intro' (hu.union hr) ((isClosed_tsupport u).union (isClosed_tsupport (u ∘ normalReflection e)))
  intro x hx
  have hx₁ : x ∉ tsupport u := fun h => hx (Or.inl h)
  have hx₂ : x ∉ tsupport (u ∘ normalReflection e) := fun h => hx (Or.inr h)
  have hu₁ := image_eq_zero_of_notMem_tsupport hx₁
  have hu₂ := image_eq_zero_of_notMem_tsupport hx₂
  simp only [Function.comp_apply] at hu₂
  simp [oddNormalExtension, hu₁, hu₂]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Glue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiability of actual functions glued along a level set. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (x : E) (f' g' : E →L[ℝ] F) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hval : ∀ y, ℓ y = 0 → f y = g y) (hder : ℓ x = 0 → f' = g') :
    HasFDerivAt (levelGlue ℓ f g) (if 0 ≤ ℓ x then f' else g') x := by
  rcases lt_trichotomy 0 (ℓ x) with hx | hx | hx
  · rw [ite_eq_left hx.le]
    apply hf.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hℓ).mem_nhds hx] with y hy
    exact ite_eq_left (le_of_lt hy)
  · have hx0 : ℓ x = 0 := hx.symm
    rw [ite_eq_left (by linarith)]
    have hp : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | 0 ≤ ℓ y} x := by
      apply hf.hasFDerivWithinAt.congr'
      · intro y hy
        exact ite_eq_left hy
      · exact hx0.ge
    have hm : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | ℓ y ≤ 0} x := by
      rw [hder hx0]
      apply hg.hasFDerivWithinAt.congr'
      · intro y hy
        by_cases hh : 0 ≤ ℓ y
        · exact (ite_eq_left hh).trans (hval y (le_antisymm hy hh))
        · exact ite_eq_right hh
      · exact hx0.le
    have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = Set.univ := by
      ext y
      simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_total 0 (ℓ y)
    simpa only [hu, hasFDerivWithinAt_univ] using hp.union hm
  · rw [ite_eq_right (not_le.mpr hx)]
    apply hg.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hℓ continuous_const).mem_nhds hx] with y hy
    exact ite_eq_right (not_le.mpr hy)

theorem contDiff_one_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) :
    ContDiff ℝ 1 (levelGlue ℓ f g) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g), ?_, ?_⟩
  · exact (hf.continuous_fderiv one_ne_zero).if_le (hg.continuous_fderiv one_ne_zero)
      continuous_const hℓ (fun x hx => hder x hx.symm)
  · intro x
    exact hasFDerivAt_levelGlue ℓ hℓ f g x _ _
      (hf.differentiable one_ne_zero x).hasFDerivAt
      (hg.differentiable one_ne_zero x).hasFDerivAt hval (hder x)

theorem fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) (x : E) :
    fderiv ℝ (levelGlue ℓ f g) x = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) x :=
  (hasFDerivAt_levelGlue ℓ hℓ f g x _ _ (hf x).hasFDerivAt (hg x).hasFDerivAt
    hval (hder x)).fderiv

theorem contDiff_two_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y) :
    ContDiff ℝ 2 (levelGlue ℓ f g) := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (levelGlue ℓ f g)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨(contDiff_one_levelGlue ℓ hℓ f g (hf.of_le (by norm_num))
    (hg.of_le (by norm_num)) hval hder).differentiable one_ne_zero, ?_, ?_⟩
  · intro h
    norm_num at h
  · have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
      funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) hval hder)
    rw [he]
    exact contDiff_one_levelGlue ℓ hℓ _ _ (hf.fderiv_right (by norm_num))
      (hg.fderiv_right (by norm_num)) hder hsec

theorem second_fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y)
    (x : E) : fderiv ℝ (fderiv ℝ (levelGlue ℓ f g)) x =
      levelGlue ℓ (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x := by
  have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
    funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) hval hder)
  rw [he]
  exact fderiv_levelGlue ℓ hℓ _ _ ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hder hsec x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary slope is the actual full differential of a function with
zero trace. Thus the interpolation estimate controls the difference of
actual differentials, not merely an independently supplied normal slope. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_boundary_fderiv_eq_normal {u : E → ℝ} {z v : E}
    (hu : DifferentiableAt ℝ u z) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z = (fderiv ℝ u z v) • innerSL ℝ v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  ext w
  let e := w - (inner ℝ v w) • v
  have he : inner ℝ v e = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
  have hde := flat_boundary_first_jet_of_local_zero hu hv hz he hzero
  change fderiv ℝ u z (w - (inner ℝ v w) • v) = 0 at hde
  rw [map_sub, map_smul] at hde
  change fderiv ℝ u z w = fderiv ℝ u z v * inner ℝ v w
  change fderiv ℝ u z w - inner ℝ v w * fderiv ℝ u z v = 0 at hde
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Jets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact boundary jets that make odd reflection twice differentiable. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem flat_boundary_hessian_zero (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (e x v w : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) x v w = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ e
  have hell : ell ≠ 0 := by
    intro hh
    have hee := congrArg (fun L : E →L[ℝ] ℝ => L e) hh
    have hn : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hee))
  have hl : ∀ᶠ y in 𝓝 x, ell y = ell x → u y = 0 := by
    filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := x))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) x) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := OAI.Analysis.PDE.Dirichlet.level_set_tangent_hessian (x := x) (v := v) (z := w) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact hv) (by rw [hder]; exact hw)
  simpa [hder] using hh

omit [FiniteDimensional ℝ E] in
theorem boundary_bilinear_reflection (e : E) (he : ‖e‖ = 1)
    (H : E →L[ℝ] E →L[ℝ] ℝ)
    (ht : ∀ v w, inner ℝ e v = 0 → inner ℝ e w = 0 → H v w = 0)
    (hn : H e e = 0) (v w : E) :
    H (normalReflection e v) (normalReflection e w) = -H v w := by
  have hp := ht (normalProjection e v) (normalProjection e w)
    (inner_normalProjection e v he) (inner_normalProjection e w he)
  simp only [normalProjection, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero] at hp
  rw [normalReflection_apply e v he, normalReflection_apply e w he]
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero]
  nlinarith only [hp]

theorem boundary_first_reflection (u : E → ℝ) (hu : Differentiable ℝ u)
    (e x : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) (v : E) :
    fderiv ℝ u x (normalReflection e v) = -fderiv ℝ u x v := by
  have hf := OAI.Analysis.PDE.Elliptic.flat_boundary_fderiv_eq_normal (hu x) he hx (Filter.Eventually.of_forall hzero)
  rw [hf]
  change (fderiv ℝ u x e) * inner ℝ e (normalReflection e v) =
    -((fderiv ℝ u x e) * inner ℝ e v)
  rw [inner_normalReflection e v he]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_C2Reflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Odd reflection is genuinely C² when the zero trace and normal second jet match. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_neg_pullback (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (L : E →L[ℝ] E) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => -u (L y))) x v w =
      -fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hfun : fderiv ℝ (fun y => -u (L y)) = fun y => -fderiv ℝ (u ∘ L) y := by
    funext y
    exact fderiv_neg
  rw [hfun]
  change fderiv ℝ (-(fderiv ℝ (u ∘ L))) x v w = _
  rw [fderiv_neg]
  change -(fderiv ℝ (fderiv ℝ (u ∘ L)) x v w) = _
  rw [OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L x v w]

theorem oddNormalExtension_jet_matching (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    (∀ x, inner ℝ e x = 0 → u x = -u (normalReflection e x)) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ u x = fderiv ℝ (fun y => -u (normalReflection e y)) x) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x =
      fderiv ℝ (fderiv ℝ (fun y => -u (normalReflection e y))) x) := by
  let R := normalReflection e
  let g := fun x => -u (R x)
  have hg : ContDiff ℝ 2 g := (hu.comp R.contDiff).neg
  have hd (x) : fderiv ℝ g x = -(fderiv ℝ u (R x)).comp R.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact (((hu.differentiable (by norm_num) (R x)).hasFDerivAt.comp x
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).neg).fderiv
  have hv (x) (hx : inner ℝ e x = 0) : u x = g x := by
    dsimp only [g, R]
    rw [normalReflection_eq_self e x he hx, hzero x hx]
    simp
  have hfirst (x) (hx : inner ℝ e x = 0) : fderiv ℝ u x = fderiv ℝ g x := by
    rw [hd]
    ext v
    change fderiv ℝ u x v = -fderiv ℝ u (R x) (R v)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_first_reflection u (hu.differentiable (by norm_num)) e x he hx hzero v, neg_neg]
  have hsecond (x) (hx : inner ℝ e x = 0) :
      fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ g) x := by
    ext v w
    have ht := second_fderiv_neg_pullback u hu R.toContinuousLinearEquiv.toContinuousLinearMap x v w
    change fderiv ℝ (fderiv ℝ g) x v w = _ at ht
    rw [ht]
    change fderiv ℝ (fderiv ℝ u) x v w = -fderiv ℝ (fderiv ℝ u) (R x) (R v) (R w)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_bilinear_reflection e he _
      (fun a b ha hb => flat_boundary_hessian_zero u hu e x a b he hx ha hb hzero)
      (hnormal x hx) v w, neg_neg]
  exact ⟨hv, hfirst, hsecond⟩

theorem contDiff_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    ContDiff ℝ 2 (oddNormalExtension e u) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  exact contDiff_two_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond

theorem second_fderiv_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0)
    (x v w : E) :
    fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x v w =
      if 0 ≤ inner ℝ e x then fderiv ℝ (fderiv ℝ u) x v w
      else -fderiv ℝ (fderiv ℝ u) (normalReflection e x) (normalReflection e v) (normalReflection e w) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  have hh := second_fderiv_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond x
  change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x = _ at hh
  rw [hh]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [levelGlue, hx]
  · simp only [levelGlue, ite_eq_right hx]
    exact second_fderiv_neg_pullback u hu (normalReflection e).toContinuousLinearEquiv.toContinuousLinearMap x v w

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Laplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual reflected Poisson equation at a flat zero-Dirichlet boundary. -/

noncomputable section
open Set InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem normalReflection_coordinate {m : ℕ} (k j : Fin m) :
    normalReflection (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if j = k then -EuclideanSpace.single j 1 else EuclideanSpace.single j 1 := by
  rw [normalReflection_apply _ _ (by simp)]
  by_cases hj : j = k
  · subst j
    simp only []
    simp [two_smul]
  · simp [hj, Ne.symm hj, EuclideanSpace.inner_single_left]

theorem laplacian_eq_normal_boundary {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0) (x : EuclideanSpace ℝ (Fin m)) (hx : x k = 0) :
    laplacian u x = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  rw [laplacian_coordinate]
  apply Finset.sum_eq_single k
  · intro j _ hj
    apply flat_boundary_hessian_zero u hu (EuclideanSpace.single k 1) x _ _ (by simp)
    · simpa [EuclideanSpace.inner_single_left] using hx
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · intro y hy
      exact hzero y (by simpa [EuclideanSpace.inner_single_left] using hy)
  · simp

theorem contDiff_odd_of_boundary_laplacian_zero {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) :
    ContDiff ℝ 2 (oddNormalExtension (EuclideanSpace.single k 1) u) := by
  apply contDiff_oddNormalExtension _ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) u hu
  · intro x hx
    exact hzero x (by simpa [EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    have hx' : x k = 0 := by simpa [EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'

theorem laplacian_oddNormalExtension {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) x =
      oddNormalExtension (EuclideanSpace.single k 1) (laplacian u) x := by
  let e := EuclideanSpace.single k (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hz (x) (hx : inner ℝ e x = 0) : u x = 0 :=
    hzero x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  have hn (x) (hx : inner ℝ e x = 0) : fderiv ℝ (fderiv ℝ u) x e e = 0 := by
    have hx' : x k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'
  rw [laplacian_coordinate]
  change (∑ j : Fin m, fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) = oddNormalExtension e (laplacian u) x
  simp_rw [second_fderiv_oddNormalExtension e he u hu hz hn]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp only [ite_eq_left hx, oddNormalExtension]
    rw [laplacian_coordinate]
  · simp only [ite_eq_right hx, oddNormalExtension]
    rw [laplacian_coordinate, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [e]
    rw [normalReflection_coordinate]
    by_cases hj : j = k <;> simp [hj]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SchauderZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The sharp flat-boundary Schauder estimate when the forcing has zero trace. -/

noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem halfspace_schauder_zero_trace_forcing {m : ℕ} (hm : 3 ≤ m)
    (k : Fin m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      (∀ x, x k = 0 → laplacian u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨2 * C, by positivity, ?_⟩
  intro u hu huc hz hl H hH hh x hx y hy
  let e := EuclideanSpace.single k (1 : ℝ)
  let U := oddNormalExtension e u
  have hU : ContDiff ℝ 2 U := contDiff_odd_of_boundary_laplacian_zero k u hu hz hl
  have hUc : HasCompactSupport U := hasCompactSupport_oddNormalExtension e u huc
  have hLap (a b : EuclideanSpace ℝ (Fin m)) :
      |laplacian U a - laplacian U b| ≤ (2 * H) * ‖a - b‖ ^ α := by
    change |laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) a -
      laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) b| ≤ _
    rw [laplacian_oddNormalExtension k u hu hz hl, laplacian_oddNormalExtension k u hu hz hl]
    apply oddNormalExtension_holder _ (by simp) _ hα.le hH
    · intro z hz'
      exact hl z (by simpa [EuclideanSpace.inner_single_left] using hz')
    · intro a ha b hb
      exact hh a (by simpa [EuclideanSpace.inner_single_left] using ha)
        b (by simpa [EuclideanSpace.inner_single_left] using hb)
  have hnormal (z) (hz' : inner ℝ e z = 0) : fderiv ℝ (fderiv ℝ u) z e e = 0 := by
    have heq : z k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hz'
    rw [← laplacian_eq_normal_boundary k u hu hz z heq]
    exact hl z heq
  have hzero (z) (hz' : inner ℝ e z = 0) : u z = 0 :=
    hz z (by simpa [e, EuclideanSpace.inner_single_left] using hz')
  have hsame (z) (hz' : 0 ≤ z k) : fderiv ℝ (fderiv ℝ U) z = fderiv ℝ (fderiv ℝ u) z := by
    ext v w
    change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) z v w = _
    rw [second_fderiv_oddNormalExtension e (by simp [e]) u hu hzero hnormal]
    simp [e, EuclideanSpace.inner_single_left, hz']
  have h := hb U hU hUc (2 * H) (by positivity) hLap y x
  rw [hsame x hx, hsame y hy] at h
  calc
    _ ≤ C * (2 * H) * ‖x - y‖ ^ α := h
    _ = (2 * C) * H * ‖x - y‖ ^ α := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SupportBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! On a fixed compact support, the halfspace Hölder seminorm controls Hessian size. -/

noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem hessian_zero_outside_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x : E) (hx : x ∉ tsupport u) : fderiv ℝ (fderiv ℝ u) x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  exact hx ((tsupport_fderiv_subset ℝ) ((tsupport_fderiv_subset ℝ) hh))

attribute [local instance] OAI.Analysis.PDE.Schauder.supportFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.supportFirstSpace
theorem halfspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H * (2 * R + 1) ^ α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R + 1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R + 1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
    have hzk : 0 ≤ z k := by simp [z] <;> linarith
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x - z‖ ≤ 2 * R + 1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x hx z hzk
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx)]
    rw [norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (by linarith : 0 ≤ 2 * R + 1) α)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_SchauderNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Elliptic normalization that preserves a prescribed flat boundary.  The
positive square root is followed by an orthogonal reflection, so neither
ellipticity nor the quantitative operator bounds are lost. -/

noncomputable section
open InnerProductSpace Matrix
open scoped RealInnerProductSpace

namespace OAI.Analysis.PDE.Schauder

theorem linearEllipticMatrix_eq_inner_adjoint {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    linearEllipticMatrix L i j =
      ⟪L.adjoint (EuclideanSpace.single i 1), L.adjoint (EuclideanSpace.single j 1)⟫ := by
  have he (i k : Fin m) : L.adjoint (EuclideanSpace.single i 1) k =
      L (EuclideanSpace.single k 1) i := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      L.adjoint_inner_left (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  simp [linearEllipticMatrix, PiLp.inner_apply, he, mul_comm]

theorem linearEllipticMatrix_comp_isometry {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    linearEllipticMatrix (L.comp (Q : _ →L[ℝ] _)) = linearEllipticMatrix L := by
  ext i j
  rw [linearEllipticMatrix_eq_inner_adjoint, linearEllipticMatrix_eq_inner_adjoint,
    ContinuousLinearMap.adjoint_comp, Q.adjoint_eq_symm]
  exact Q.symm.inner_map_map _ _

/-- An invertible map can be postcomposed with an isometry so that its normal
row is a positive multiple of the prescribed unit normal. -/
theorem exists_normal_row_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E ≃L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (c : ℝ), 0 < c ∧
      (∀ x, ⟪e, L (Q x)⟫ = c * ⟪e, x⟫) := by
  let w := L.toContinuousLinearMap.adjoint e
  have hw : w ≠ 0 := by
    intro hzero
    have h := L.toContinuousLinearMap.adjoint_inner_left (L.symm e) e
    change ⟪w, L.symm e⟫ = ⟪e, L (L.symm e)⟫ at h
    simp [hzero, he] at h
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hc.ne']
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  have hscale : w = ‖w‖ • Q e := by
    rw [hQ]
    simp [v, smul_smul, hc.ne']
  refine ⟨Q, ‖w‖, hc, ?_⟩
  intro x
  calc
    ⟪e, L (Q x)⟫ = ⟪w, Q x⟫ :=
      (L.toContinuousLinearMap.adjoint_inner_left (Q x) e).symm
    _ = ‖w‖ * ⟪Q e, Q x⟫ := by
      conv_lhs => rw [hscale, real_inner_smul_left]
    _ = ‖w‖ * ⟪e, x⟫ := by rw [Q.inner_map_map]

/-- A positive definite matrix has a square-root normalization preserving the
chosen positive halfspace and its boundary, with the usual ellipticity bounds. -/
theorem exists_boundary_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (c : ℝ),
      0 < c ∧ linearEllipticMatrix L.toContinuousLinearMap = A ∧
      (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L₀, hL₀, hnorm, hinv⟩ :=
    exists_elliptic_normalization_bounded A hA hell hΛ hlower hupper
  obtain ⟨Q, c, hc, hQ⟩ := exists_normal_row_isometry L₀
    (EuclideanSpace.single k 1) (by simp)
  let L := Q.toContinuousLinearEquiv.trans L₀
  have hL : L.toContinuousLinearMap = L₀.toContinuousLinearMap.comp (Q : _ →L[ℝ] _) := rfl
  refine ⟨L, c, hc, ?_, ?_, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_comp_isometry, hL₀]
  · intro x
    simpa [L, EuclideanSpace.inner_single_left] using hQ x
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    change ‖L₀ (Q x)‖ ≤ _
    calc
      _ ≤ ‖L₀.toContinuousLinearMap‖ * ‖Q x‖ := L₀.toContinuousLinearMap.le_opNorm _
      _ ≤ Real.sqrt Λ * ‖x‖ := by rw [Q.norm_map]; gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    change ‖Q.symm (L₀.symm x)‖ ≤ _
    rw [Q.symm.norm_map]
    exact (L₀.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg x))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Affine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Affine changes of variables for genuine derivatives and Hölder data. -/

noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem second_fderiv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x₀ x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => u (x₀ + L y))) x v w =
      fderiv ℝ (fderiv ℝ u) (x₀ + L x) (L v) (L w) := by
  let φ := fun y => x₀ + L y
  have hφ (y) : HasFDerivAt φ L y := by
    simpa only [zero_add] using (L.hasFDerivAt (x := y)).const_add x₀
  have hφc : ContDiff ℝ 2 φ := contDiff_const.add L.contDiff
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ φ)) := (hu.comp hφc).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ φ) y w) = fun y => fderiv ℝ u (φ y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) (hφ y).differentiableAt, (hφ y).fderiv]
    rfl
  change fderiv ℝ (fderiv ℝ (u ∘ φ)) x v w = _
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (φ y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ φ := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    (hφ x).differentiableAt, (hφ x).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (φ x) (L w) (L v) (hD.differentiable one_ne_zero _)]

theorem nondivergence_dilate {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    nondivergenceOperator (fun y => A (x₀ + r • y)) (fun y => u (x₀ + r • y)) x =
      r ^ 2 * nondivergenceOperator A u (x₀ + r • x) := by
  have hD (v w : EuclideanSpace ℝ (Fin m)) :=
    second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ x v w
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hD
  unfold nondivergenceOperator
  simp_rw [hD]
  simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Freeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Small supported coefficient fields obtained by actual freezing and dilation. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_small_positive_rpow_mul {α K ε ρ : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ K * r ^ α < ε := by
  obtain ⟨t, ht, hKt⟩ := exists_pos_mul_lt hε K
  let r := min ρ (t ^ α⁻¹) / 2
  have hroot : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
  have hr : 0 < r := by dsimp [r] <;> positivity
  have hrρ : r < ρ := by dsimp [r] <;> linarith [min_le_left ρ (t ^ α⁻¹)]
  have hrt : r < t ^ α⁻¹ := by dsimp [r] <;> linarith [min_le_right ρ (t ^ α⁻¹)]
  have hrpow : r ^ α < t := by
    have hh := Real.rpow_lt_rpow hr.le hrt hα
    rw [Real.rpow_inv_rpow ht.le hα.ne'] at hh
    exact hh
  exact ⟨r, hr, hrρ, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrpow.le hK) (by nlinarith)⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Congruence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Constant real matrix congruences of the nondivergence operator. -/

noncomputable section
open Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem sum_four_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem bilinear_matrix_congruence {m : ℕ}
    (H : EuclideanHessian m) (A P : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ k, ∑ l, (P * A * P.transpose) k l *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  have he : (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * (P k i * P l j *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [euclidean_bilinear_expansion H]
    simp only [toEuclideanCLM_single, Finset.mul_sum]
  rw [he, sum_four_exchange]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem nondivergence_comp_affine_matrix {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P : Matrix (Fin m) (Fin m) ℝ) (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      ∑ k, ∑ l, (P * A x * P.transpose) k l *
        fderiv ℝ (fderiv ℝ u) (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x)
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  unfold nondivergenceOperator
  simp_rw [second_fderiv_comp_affine u hu]
  exact bilinear_matrix_congruence _ _ _

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_AffineHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hölder fields under arbitrary affine coordinate changes. -/

noncomputable section
open Set Metric Matrix
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem matrix_congruence_cancel {m : ℕ} (P Q A : Matrix (Fin m) (Fin m) ℝ)
    (hPQ : P * Q = 1) : P * (Q * A * Q.transpose) * P.transpose = A := by
  calc
    _ = (P * Q) * A * (P * Q).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hPQ, Matrix.transpose_one, one_mul, mul_one]

theorem nondivergence_conjugated_affine {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1)
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator
      (fun y => Q * A (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) * Q.transpose)
      (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      nondivergenceOperator A u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x) := by
  rw [nondivergence_comp_affine_matrix _ u hu P]
  simp only [matrix_congruence_cancel P Q _ hPQ, nondivergenceOperator]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MatrixBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative entrywise bounds for the matrix coordinate changes. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryMatrixGroup
theorem elementwise_norm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ‖A * B‖ ≤ (m : ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin m, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

theorem elementwise_norm_transpose_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A.transpose‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A

attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryMatrixOperatorGroup
theorem norm_matrixCongruenceCLM_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixCongruenceCLM P‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖P * A * P.transpose‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 * ‖A‖
  calc
    _ ≤ (m : ℝ) * ‖P * A‖ * ‖P.transpose‖ := elementwise_norm_mul_le _ _
    _ ≤ (m : ℝ) * ((m : ℝ) * ‖P‖ * ‖A‖) * ‖P‖ := by
      gcongr
      · exact elementwise_norm_mul_le P A
      · exact elementwise_norm_transpose_le P
    _ = _ := by ring

theorem norm_matrix_of_euclideanCLM_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L‖ ≤ ‖L‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  apply (Matrix.norm_le_iff (norm_nonneg L)).mpr
  intro i j
  have he : P i j = L (EuclideanSpace.single j 1) i := by
    rw [← hP]
    exact (toEuclideanCLM_single P i j).symm
  change ‖P i j‖ ≤ ‖L‖
  rw [he]
  have hi := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) (L (EuclideanSpace.single j 1))
  have hj := L.le_opNorm (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, one_mul, PiLp.norm_single, norm_one,
    map_one, one_mul, mul_one] at hi hj
  have hcoord : ‖L (EuclideanSpace.single j 1) i‖ ≤ ‖L (EuclideanSpace.single j 1)‖ := by
    simpa only [Real.norm_eq_abs] using hi
  exact hcoord.trans hj

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Normalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary-preserving elliptic normalization in matrix coordinates. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem normalization_matrices_of_equiv {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (hL : linearEllipticMatrix L.toContinuousLinearMap = A) :
    ∃ P Q : Matrix (Fin m) (Fin m) ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖P‖ ≤ ‖L.toContinuousLinearMap‖ ∧ ‖Q‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨P, Q, hP, hQ, hPQ, hQP, ?_, norm_matrix_of_euclideanCLM_le _, norm_matrix_of_euclideanCLM_le _⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]

theorem exists_boundary_normalization_matrices {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      ‖Q‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, c, hc, hL, hnormal, hnorm, hinv⟩ :=
    exists_boundary_elliptic_normalization_bounded A hA k hell hΛ hlower hupper
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hQA, _, hQnorm⟩ := normalization_matrices_of_equiv L A hL
  exact ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hnorm, hinv, hQnorm.trans hinv⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Unnormalize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative return from a boundary-preserving linear coordinate change.
The constant stays linear in the supplied Hölder bound. -/

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem halfspace_hessian_holder_of_affine {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0)
    {s α H N c : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hc : 0 < c) (hnormal : ∀ x, L x k = c * x k)
    (hh : ∀ x ∈ ball 0 s, 0 ≤ x k → ∀ y ∈ ball 0 s, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)), 0 ≤ x k →
      ∀ y ∈ ball x₀ (s / (N + 1)), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hinvHalf (z) (hz : 0 ≤ z k) : 0 ≤ (inv z) k := by
    have heq := hnormal (inv z)
    change (L (L.symm (z - x₀))) k = c * (inv z) k at heq
    rw [L.apply_symm_apply] at heq
    have hck : 0 ≤ c * (inv z) k := by simpa [← heq, hx₀] using hz
    exact nonneg_of_mul_nonneg_right hck hc
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx hxk y hy hyk
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) (hinvHalf x hxk) _ (hinv y hy) (hinvHalf y hyk))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_ScaledEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative affine geometry for normalized boundary balls. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem tsupport_radialCutoff_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : tsupport (radialCutoff (E := E) r) ⊆ closedBall 0 (2 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hn)))

theorem norm_scaledLinearEquiv_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.symm.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').symm.toContinuousLinearMap‖ ≤ r⁻¹ * N := by
  change ‖r⁻¹ • L.symm.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hr.le)

theorem norm_scaledLinearEquiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').toContinuousLinearMap‖ ≤ r * N := by
  change ‖r • L.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hN hr.le

theorem scaled_boundary_affine_mem_ball {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {r N ρ : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hLn : ‖L.toContinuousLinearMap‖ ≤ N)
    (hrρ : r < ρ / (N + 1)) (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ ≤ 1) :
    x₀ + L (r • x) ∈ ball x₀ ρ := by
  change ‖x₀ + L (r • x) - x₀‖ < ρ
  rw [add_sub_cancel_left]
  have hbound : r * (N + 1) < ρ := (lt_div_iff₀ (by positivity)).mp hrρ
  calc
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖r • x‖ := L.toContinuousLinearMap.le_opNorm _
    _ ≤ N * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc
        _ ≤ N * (r * 1) := by gcongr
        _ = _ := by ring
    _ < ρ := by nlinarith

theorem scaled_boundary_affine_coordinate {m : ℕ} (k : Fin m)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0) {r c : ℝ}
    (hnormal : ∀ x, L x k = c * x k) (x : EuclideanSpace ℝ (Fin m)) :
    (x₀ + L (r • x)) k = (r * c) * x k := by
  simp only [PiLp.add_apply, hnormal, hx₀, zero_add, PiLp.smul_apply, smul_eq_mul]
  ring

theorem hessian_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fderiv ℝ (fun y => radialCutoff r y * u y)) x = fderiv ℝ (fderiv ℝ u) x := by
  have he : (fun y => radialCutoff r y * u y) =ᶠ[𝓝 x] u := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [hb] with y hy
    rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
  exact ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniformCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformCutoffFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformCutoffFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformCutoffSecondGroup
/-- One fixed cutoff converts jet bounds on the halfball of radius two
into Hessian bounds on the entire closed halfspace. -/
theorem exists_halfspace_radial_cutoff_jet_bound (k : Fin m)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v ({x | 0 ≤ x k} ∩ closedBall 0 2) α N →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let T : Set E := {x | 0 ≤ x k}
  let S := T ∩ closedBall (0 : E) 2
  let η : E → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1/2)
  have hTc : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have hSc : IsCompact S := (isCompact_closedBall (0 : E) 2).inter_left hTc
  have hη : ContDiff ℝ 3 η := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hs : tsupport η ⊆ closedBall (0 : E) 1 := by
    have hh : tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (1/2) : E → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      OAI.Analysis.PDE.Schauder.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη hSc hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv
    hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0 : E) 1) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x (hxT : x ∈ T) : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0 : E) 2
    · exact hFn x ⟨hxT,hx⟩
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F T 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) hFnT hFh
  constructor
  · intro x hx
    exact (hFnT x hx).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x hx y hy
    have hh := hFhT x hx y hy
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.one_rpow, div_one] at hh
    exact hh.trans_eq (by ring)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniformLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem localization_affine_first (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (A : E →L[ℝ] E) (b x : E) :
    fderiv ℝ (fun z ↦ v (b+A z)) x = (fderiv ℝ v (b+A x)).comp A := by
  have ha : HasFDerivAt (fun z ↦ b+A z) A x := by
    simpa only [zero_add] using A.hasFDerivAt.const_add b
  exact ((hv.differentiable (by norm_num) _).hasFDerivAt.comp x ha).fderiv

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformLinearFirstSpace
theorem localization_affine_second_norm (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (A : E →L[ℝ] E) (b x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  exact OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A b x

theorem localization_affine_second_sub_norm (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (A : E →L[ℝ] E) (b x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x-
      fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  intro a c
  simp only [sub_apply, OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A]

theorem affineJetConstant_bounds {P α : ℝ} (hP : 0 ≤ P) :
    0 < affineJetConstant P α ∧ 1 ≤ affineJetConstant P α ∧
    P ≤ affineJetConstant P α ∧ P^2 ≤ affineJetConstant P α ∧
    P^α ≤ affineJetConstant P α ∧ P^α*P ≤ affineJetConstant P α ∧
    P^α*P^2 ≤ affineJetConstant P α := by
  have hpow := Real.rpow_nonneg hP α
  have hsq := sq_nonneg P
  have h1 := mul_nonneg hpow hP
  have h2 := mul_nonneg hpow hsq
  unfold affineJetConstant
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem localization_affine_rpow (A : E →L[ℝ] E) (b x y : E)
    {P α : ℝ} (hP : 0 ≤ P) (hA : ‖A‖ ≤ P) (hα : 0 ≤ α) :
    ‖(b+A x)-(b+A y)‖^α ≤ P^α*‖x-y‖^α := by
  have he : (b+A x)-(b+A y) = A (x-y) := by rw [map_sub]; abel
  rw [he, ← Real.mul_rpow hP (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hα

/-- Bounded affine precomposition preserves all three Hölder jet bounds,
with a constant depending only on the upper bound for the linear part. -/
theorem C2JetHolderBoundsOn.affine_uniform
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) {S T : Set E} {α N P : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hα : 0 ≤ α)
    (hb : C2JetHolderBoundsOn v S α N) (A : E →L[ℝ] E) (b : E)
    (hA : ‖A‖ ≤ P) (himage : MapsTo (fun z ↦ b+A z) T S) :
    C2JetHolderBoundsOn (fun z ↦ v (b+A z)) T α (affineJetConstant P α*N) := by
  obtain ⟨_,hq0,hq1,hq2,hqa,hqa1,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hd x y := localization_affine_rpow A b x y hP hA hα
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (hb.value _ (himage hx)).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hq0 hN)
  · intro x hx
    rw [localization_affine_first v hv A]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*P := mul_le_mul (hb.first _ (himage hx)) hA (norm_nonneg _) hN
      _ = P*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := localization_affine_second_norm v hv A b x
      _ ≤ N*P^2 := mul_le_mul (hb.second _ (himage hx)) hA2 (sq_nonneg _) hN
      _ = P^2*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ N*‖(b+A x)-(b+A y)‖^α := hb.value_sub _ (himage hx) _ (himage hy)
      _ ≤ N*(P^α*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hd x y) hN
      _ = (P^α*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [localization_affine_first v hv A,localization_affine_first v hv A]
    have he : (fderiv ℝ v (b+A x)).comp A-(fderiv ℝ v (b+A y)).comp A =
        (fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)).comp A := by ext z; rfl
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P := mul_le_mul
        (hb.first_sub _ (himage hx) _ (himage hy)) hA (norm_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) hP
      _ = (P^α*P*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa1 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm v hv A b x y
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul
        (hb.second_sub _ (himage hx) _ (himage hy)) hA2 (sq_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) (sq_nonneg _)
      _ = (P^α*P^2*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem normalized_linear_mapsTo_halfball (k : Fin m) (L : E →L[ℝ] E)
    {r K R : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : ‖L‖ ≤ K)
    (hrK : r*K < R/2) (hp : MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k}) :
    MapsTo (fun z ↦ L (r • z)) ({x | 0 ≤ x k} ∩ closedBall 0 2)
      ({x | 0 ≤ x k} ∩ closedBall 0 R) := by
  intro x hx
  constructor
  · apply hp
    change 0 ≤ (r • x) k
    simp only [PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg hr hx.1
  · have hxnorm : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx.2
    rw [mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖L‖*‖r • x‖ := L.le_opNorm _
      _ = ‖L‖*(r*‖x‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      _ ≤ K*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hxnorm hr)
        (mul_nonneg hr (norm_nonneg _)) hK
      _ ≤ R := by nlinarith

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformChartFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformChartFirstSpace
/-- Uniform localization for every bounded halfspace-preserving linear
change of variables. The constant precedes the linear map and solution. -/
theorem exists_uniform_halfspace_chart_hessian_bound
    (k : Fin m) (G : E → E) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (_ : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set E} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : E →L[ℝ] E, ‖L‖ ≤ K →
      MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k} →
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  let S : Set E := {x | 0 ≤ x k} ∩ closedBall 0 R
  have hHc : IsClosed ({x : E | 0 ≤ x k}) := isClosed_le continuous_const (by fun_prop)
  have hHv : Convex ℝ ({x : E | 0 ≤ x k}) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x+b • y) k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hSc : IsCompact S := (isCompact_closedBall (0 : E) R).inter_left hHc
  have hSv : Convex ℝ S := hHv.inter (convex_closedBall 0 R)
  obtain ⟨B,hB,hGB⟩ := exists_chart_jet_holder_bound G hG hSc hSv himage
    (hΩK := hΩK) hα hα1
  obtain ⟨D,hD,hcut⟩ := exists_halfspace_radial_cutoff_jet_bound k hα hα1
  let P := r*K
  have hP : 0 ≤ P := mul_nonneg hr.le hK
  let Q := affineJetConstant P α
  have hQ : 0 < Q := (affineJetConstant_bounds (α := α) hP).1
  refine ⟨D*(Q*B),by positivity,?_⟩
  intro L hL hp u hu U hU₀ hU₁ hU₂
  let A : E →L[ℝ] E := r • L
  have hA : ‖A‖ ≤ P := by
    dsimp [A,P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hL hr.le
  have hmap : MapsTo (fun z ↦ (0 : E)+A z) ({x | 0 ≤ x k} ∩ closedBall 0 2) S := by
    simpa only [zero_add,A,smul_apply,map_smul] using
      normalized_linear_mapsTo_halfball k L hr.le hK hL hrK hp
  let v := fun z ↦ u (G z)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hbase : C2JetHolderBoundsOn v S α (B*‖U‖) := hGB u hu U hU₀ hU₁ hU₂
  have hpull := hbase.affine_uniform hv (mul_nonneg hB.le (norm_nonneg U)) hP hα A 0 hA hmap
  have hvc : ContDiff ℝ 2 (fun z ↦ v ((0:E)+A z)) := hv.comp (contDiff_const.add A.contDiff)
  have hh := hcut (fun z ↦ v ((0:E)+A z)) hvc (Q*(B*‖U‖)) (by positivity) hpull
  simpa only [v,zero_add,A,smul_apply,map_smul,mul_assoc] using hh

/-- Coordinate-preserving equivalences used in boundary normalization
are covered by the same uniform constant; no inverse norm is required. -/
theorem exists_uniform_halfspace_equiv_chart_hessian_bound
    (k : Fin m) (G : E → E) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (hR : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set E} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : E ≃L[ℝ] E, ‖L.toContinuousLinearMap‖ ≤ K →
      (∃ c : ℝ, 0 < c ∧ ∀ z : E, (L z) k = c*z k) →
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_halfspace_chart_hessian_bound k G hG hR hr hK hrK
    himage (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro L hL ⟨c,hc,he⟩
  apply hbound L.toContinuousLinearMap hL
  intro z hz
  change 0 ≤ (L z) k
  rw [he]
  exact mul_nonneg hc.le hz

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_Average
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative endpoint bounds for the actual segment average of a smooth coefficient. -/

noncomputable section
open Set Metric _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder

theorem continuous_of_holder_bound {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    {f : X → F} {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : Continuous f := by
  have he := OAI.Analysis.PDE.Dirichlet.equicontinuous_of_uniform_holder (u := fun _ : Unit => f) hα (fun _ => hf)
  exact he.continuous ()

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_Dilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform lower-jet Hölder bounds under a fixed localization dilation. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

theorem norm_holderLinearAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα f x₀ L‖ ≤ (1 + ‖L‖ ^ α) * ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (x₀ + L x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (norm_nonneg L) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
    rw [dist_eq_norm, he] at hh
    have hb := Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm (x - y)) hα
    rw [Real.mul_rpow (norm_nonneg L) (norm_nonneg (x - y))] at hb
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg f)).trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]

theorem fderiv_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (L : E →L[ℝ] E) :
    fderiv ℝ (fun y => u (x₀ + L y)) x = (fderiv ℝ u (x₀ + L x)).comp L := by
  have hd : HasFDerivAt (fun y : E => x₀ + L y) L x := by
    simpa only [zero_add] using (L.hasFDerivAt (x := x)).const_add x₀
  simpa only [Function.comp_def] using ((hu _).hasFDerivAt.comp x hd).fderiv

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! One-sided mollification for interpolation on a closed halfspace.
The convolution is centered one kernel radius inward, so no value or
derivative bound on the other side of the boundary is used. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem norm_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin m)) : ‖inwardMollifierPoint k R x - x‖ = R := by
  simp [inwardMollifierPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]

theorem halfspace_of_near_inwardMollifierPoint {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k)
    (hy : ‖y - inwardMollifierPoint k R x‖ ≤ R) : 0 ≤ y k := by
  have hc := (PiLp.norm_apply_le (y - inwardMollifierPoint k R x) k).trans hy
  change ‖y k - inwardMollifierPoint k R x k‖ ≤ R at hc
  rw [inwardMollifierPoint_coordinate, Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).1
  linarith

theorem halfspace_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k) (hy : ‖y‖ ≤ R) :
    0 ≤ (inwardMollifierPoint k R x - y) k := by
  have hc := (PiLp.norm_apply_le y k).trans hy
  rw [Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).2
  change 0 ≤ inwardMollifierPoint k R x k - y k
  rw [inwardMollifierPoint_coordinate]
  linarith

theorem smoothData_error_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |smoothData φ f (inwardMollifierPoint k φ.rOut x) - f x| ≤ 2 * H * φ.rOut ^ α := by
  let z := inwardMollifierPoint k φ.rOut x
  have hz : 0 ≤ z k := by dsimp [z]; rw [inwardMollifierPoint_coordinate]; linarith [φ.rOut_pos]
  have herr : |smoothData φ f z - f z| ≤ H * φ.rOut ^ α := by
    have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
      (x₀ := z) (ε := H * φ.rOut ^ α) (fun y hy ↦ ?_)
    · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
    · have hy' : ‖y-z‖ ≤ φ.rOut := by simpa only [mem_ball, dist_eq_norm] using hy.le
      have hyk : 0 ≤ y k := halfspace_of_near_inwardMollifierPoint k hx hy'
      rw [dist_eq_norm, Real.norm_eq_abs]
      exact (hh y hyk z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hy' hα) hH)
  have hzx := hh z hz x hx
  rw [norm_inwardMollifierPoint_sub k φ.rOut_pos.le] at hzx
  have ht := abs_add_le (smoothData φ f z - f z) (f z - f x)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (by linarith)

theorem mollifier_hessian_bound_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M)
    (x v w : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v *
      u (inwardMollifierPoint k φ.rOut x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) φ.rOut
    · have hyn : ‖y‖ ≤ φ.rOut := by simpa only [mem_closedBall, dist_zero_right] using hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hbound _ (halfspace_inwardMollifierPoint_sub k hx hyn)) (abs_nonneg _)
    · have hy' : y ∉ tsupport (fderiv ℝ (φ.normed volume)) := by
        intro h
        apply hy
        rw [← φ.tsupport_normed_eq (μ := volume)]
        exact tsupport_fderiv_subset ℝ h
      rw [fderiv_of_notMem_tsupport ℝ hy']
      simp
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y ↦ M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h

theorem halfspace_hessian_interpolation_mollifier {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m))) {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
        2 * (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ 2 * H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' : ∀ a, 0 ≤ a k → ∀ b, 0 ≤ b k →
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a-b‖ ^ α := by
      intro a ha b hb
      exact (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans
        (hh a ha b hb)
    have he := smoothData_error_halfspace k φ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x hx
    rw [← second_fderiv_smoothData φ u hu huc _ v w] at he
    have hb := mollifier_hessian_bound_halfspace k φ u hu huc hM hbound x v w hx
    have ht := abs_add_le
      (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
    rw [sub_add_cancel, abs_sub_comm] at ht
    exact ht.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (2 * H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B]
      ring

theorem halfspace_hessian_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun j ↦ 2 * (m : ℝ) * m * (standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul (2 * (m : ℝ) * m)
  obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := halfspace_hessian_interpolation_mollifier k (standardMollifier m j) hα.le
  refine ⟨B+1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  exact (hb u hu huc H M hH hM hbound hh x hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right hj.le hH)
      (mul_le_mul_of_nonneg_right (by linarith) hM))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceLowerJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

theorem convex_coordinate_halfspace {m : ℕ} (k : Fin m) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x k + b * y k
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem halfspace_fderiv_lipschitz {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D : ℝ}
    (hD : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ D * ‖x-y‖ := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  intro x hx y hy
  exact (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hDu.differentiable one_ne_zero z) hD hy hx

theorem euclidean_linear_norm_le_of_entries {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ i : Fin m, |A (EuclideanSpace.single i 1)| ≤ D) : ‖A‖ ≤ (m : ℝ) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have he : A v = ∑ i : Fin m, v i * A (EuclideanSpace.single i 1) := by
    calc
      A v = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) := congrArg A hv.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, |v i * A (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ‖v‖ * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (hA i) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * D * ‖v‖ := by simp <;> ring

/-- Unit forward segments stay in the closed halfspace. The mean-value
theorem on these segments bounds every first derivative without using
values from the opposite side of the boundary. -/
theorem halfspace_gradient_bound {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M) :
    ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2 * M) := by
  intro x hx
  apply euclidean_linear_norm_le_of_entries _ (by positivity)
  intro i
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvk : 0 ≤ v k := by simp [v, PiLp.single_apply]; split_ifs <;> norm_num
  have hline (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (x + t • v) k := by
    change 0 ≤ x k + t * v k
    exact add_nonneg hx (mul_nonneg ht hvk)
  let f : ℝ → ℝ := fun t ↦ u (x + t • v)
  have hf (t : ℝ) : HasDerivAt f (fderiv ℝ u (x + t • v) v) t := by
    have h := (hu.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa only [one_smul, Function.comp_def, id_eq, f] using h
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t ↦ (hf t).continuousAt)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ fderiv ℝ u (x + t • v) v) (by norm_num : (0 : ℝ) < 1)
    hfc.continuousOn (fun t _ ↦ hf t)
  simp only [f, one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  have hLip := halfspace_fderiv_lipschitz k hu hH x hx (x+t•v) (hline t ht.1.le)
  have hdist : ‖x - (x+t•v)‖ = t := by
    rw [norm_sub_rev]
    simp only [add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht.1, mul_one]
  rw [hdist] at hLip
  have hentry : |fderiv ℝ u x v - fderiv ℝ u (x+t•v) v| ≤ D := by
    have hh := (fderiv ℝ u x - fderiv ℝ u (x+t•v)).le_opNorm v
    simp only [sub_apply, Real.norm_eq_abs, hv, mul_one] at hh
    exact hh.trans (hLip.trans (by nlinarith [ht.2]))
  have hslope : |fderiv ℝ u (x+t•v) v| ≤ 2 * M := by
    rw [he]
    exact (abs_sub _ _).trans (by
      have ha := hbound (x+v) (by simpa only [one_smul] using hline 1 zero_le_one)
      have hb := hbound x hx
      linarith)
  have hh := abs_add_le (fderiv ℝ u x v - fderiv ℝ u (x+t•v) v)
    (fderiv ℝ u (x+t•v) v)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hentry hslope)

theorem halfspace_holder_of_bounded_lipschitz {m : ℕ} (k : Fin m)
    {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin m) → F)
    {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hu : ∀ x, 0 ≤ x k → ‖f x‖ ≤ U)
    (hl : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ L * ‖x-y‖) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ (L + 2*U) * ‖x-y‖ ^ α := by
  intro x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hu x hx, hu y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceLowerInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

/-- On a closed halfspace, all lower jets can be absorbed into an
arbitrarily small multiple of the top Hölder seminorm. No norm of an
extension outside the halfspace enters the estimate. -/
theorem halfspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |u x-u y| ≤ (ε * H + B * M) * ‖x-y‖ ^ α) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε * H + B * M) * ‖x-y‖ ^ α) := by
  let c : ℝ := 1 + 2 * m
  have hc : 0 < c := by dsimp [c] <;> positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_hessian_interpolation k hα (div_pos hε hc)
  let B : ℝ := c * B₀ + 4 * m + 3
  have hB : 0 < B := by dsimp [B] <;> positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε / c) * H + B₀ * M
  let G : ℝ := m * (D + 2 * M)
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hG : 0 ≤ G := by dsimp [G] <;> positivity
  have hHess : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D :=
    hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ G :=
    halfspace_gradient_bound k hu hD hM hHess hbound
  have hcore : c * D = ε * H + c * B₀ * M := by
    dsimp [D]
    field_simp

  have hDle : D ≤ ε * H + B * M := by
    have hc1 : 1 ≤ c := by dsimp [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hc1 hD
    dsimp [B]
    nlinarith
  have hGG : G ≤ ε * H + B * M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hFU : G + 2*M ≤ ε * H + B*M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hDG : D + 2*G ≤ ε * H + B*M := by
    have heq : D + 2*G = c*D + 4*m*M := by dsimp [G, c] <;> ring
    rw [heq, hcore]
    dsimp [B]
    nlinarith
  have hLipU : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |u x-u y| ≤ G * ‖x-y‖ := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using
      (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hu.differentiable (by norm_num) z) hGrad hy hx
  have hHolderU := halfspace_holder_of_bounded_lipschitz k u hα.le hα1 hM hG
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hLipU x hx y hy)
  have hHolderD := halfspace_holder_of_bounded_lipschitz k (fderiv ℝ u) hα.le hα1 hG hD
    hGrad (halfspace_fderiv_lipschitz k hu hHess)
  refine ⟨fun x hx ↦ (hHess x hx).trans hDle, fun x hx ↦ (hGrad x hx).trans hGG, ?_, ?_⟩
  · intro x hx y hy
    have h := hHolderU x hx y hy
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (hHolderD x hx y hy).trans
      (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_LocalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform local lower-jet estimates in boundary-normalized coordinates. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem norm_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ u x‖ ≤
      ‖fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖ := by
  have he : (fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))).comp L.symm.toContinuousLinearMap =
      fderiv ℝ u x := by
    have hd := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num))
      x₀ (L.symm (x-x₀)) L.toContinuousLinearMap
    change fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀)) = _ at hd
    rw [hd]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.apply_symm_apply, add_sub_cancel]
  rw [← he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem norm_second_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖^2 := by
  apply bilinear_norm_le_pullback
  intro v w
  have hd := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀
    (L.symm (x-x₀)) (L.symm v) (L.symm w)
  simpa only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, add_sub_cancel] using hd.symm

theorem fderiv_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fun y => radialCutoff r y * u y) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
  filter_upwards [hb] with y hy
  rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]

theorem affine_halfspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J → ∀ c : ℝ, 0 < c →
      (∀ z, L z k = c * z k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)), x₀ k = 0 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)), 0 ≤ x k →
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C] <;> positivity
  obtain ⟨B, hB, hb⟩ := halfspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn c hc hnormal x₀ hx₀ u hu H M hH hM hbound hh x hx hxk
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hzk : 0 ≤ z k := by
    have he := hnormal z
    have he' : c * z k = x k := by
      rw [← he]
      simp only [z, L.apply_symm_apply, PiLp.sub_apply, hx₀, sub_zero]
    exact nonneg_of_mul_nonneg_right (by rw [he']; exact hxk) hc
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z hzk
  have h2 := hess z hzk
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hCJ : J ≤ C := by dsimp only [C] <;> nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C] <;> linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z hzk
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hölder coefficients under a boundary-preserving linear normalization. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem norm_normalizedHolderCoefficient_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    ‖normalizedHolderCoefficient hα A x₀ L Q‖ ≤
      ((m : ℝ)^2*‖Q‖^2*(1+‖L‖^α))*‖A‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le (matrixCongruenceCLM Q) _).trans
  have hm := norm_matrixCongruenceCLM_le Q
  have ha := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα A x₀ L
  exact (mul_le_mul hm ha (norm_nonneg _) (by positivity)).trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_NormalizedFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniform normalized Hölder coefficient family, preserving the boundary. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_boundary_normalized_holder_field {m : ℕ} {α ell Λ N : ℝ}
    (hα : 0 ≤ α) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (_ : 0 ≤ N)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hAn : ‖A‖ ≤ N) (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hA : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q) 0 = 1 ∧
      ‖normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q‖ ≤
        ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N ∧
      (∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → ∀ x,
        nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q))
          (fun y => u (x₀ + L y)) x = nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L x)) := by
  obtain ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hLn, hLin, hQn⟩ :=
    exists_boundary_normalization_matrices (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) hA k hell hΛ hlower hupper
  refine ⟨L, Q, c, hc, hnormal, hLn, hLin, ?_, ?_, ?_⟩
  · simpa only [normalizedHolderCoefficient_value, map_zero, add_zero] using hQA
  · apply (norm_normalizedHolderCoefficient_le hα A x₀ L.toContinuousLinearMap Q).trans
    gcongr
  · intro u hu x
    have heq := nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u hu P Q hPQ x₀ x
    have hLfun : (fun y => x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) = (fun y => x₀ + L y) := by
      rw [hP]
      rfl
    change nondivergenceOperator (fun y => Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L y) * Q.transpose)
      (fun y => u (x₀ + L y)) x = _
    simpa only [hLfun, hP, ContinuousLinearEquiv.coe_coe, normalizedHolderCoefficient_value] using heq

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Freeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A common coefficient-freezing radius for an entire bounded Hölder family. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_uniform_small_localized_difference
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α N ε ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α), ‖f‖ ≤ N → ∀ x₀ : E,
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ < ε ∧ (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨C, hC, hb⟩ := exists_localized_difference_holder (E := E) (F := F) hα.le hα1.le
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_small_positive_rpow_mul hα
    (mul_nonneg hC.le hN) hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro f hf x₀
  obtain ⟨B, hval, hn, hs⟩ := hb f x₀ r hr.le
  refine ⟨B, hval, hn.trans_lt ?_, hs⟩
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le)
    (Real.rpow_nonneg hr.le α)
  exact hbound.trans_lt (by simpa only [mul_assoc] using hsmall)

theorem exists_uniform_halfspace_freezing {m : ℕ} {α N ε ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0 = 1 →
        ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ < ε ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨r, hr, hrρ, hB⟩ := exists_uniform_small_localized_difference
    (E := EuclideanSpace ℝ (Fin m)) (F := Matrix (Fin m) (Fin m) ℝ) hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hval, hn, hs⟩ := hB A hA 0
  refine ⟨B, hn, ?_, hs⟩
  intro x hx
  rw [hval, radialCutoff_one zero_lt_one hx, one_smul]
  simp only [dilatedDifference, hA0, zero_add, sub_sub_cancel]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_UniformFreeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform coefficient freezing directly at the absorption threshold. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_uniform_absorbable_halfspace_freezing {m : ℕ} {α N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0 = 1 →
        ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ ≤ 1 ∧ P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  let D := P * (m : ℝ) * m * (1 + (3 : ℝ)^α)
  have hD : 0 ≤ D := by dsimp only [D] <;> positivity
  let ε := 1 / (2 * (D + 1))
  have hε : 0 < ε := by dsimp only [ε] <;> positivity
  have hεone : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hDε : D * ε ≤ 1 / 2 := by
    change D * (1 / (2 * (D + 1))) ≤ 1 / 2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨r, hr, hrρ, hb⟩ := exists_uniform_halfspace_freezing hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hBn, hBval, hBs⟩ := hb A hA hA0
  refine ⟨B, hBn.le.trans hεone, ?_, hBval, hBs⟩
  calc
    _ = D * ‖B‖ := by dsimp only [D] <;> ring
    _ ≤ D * ε := mul_le_mul_of_nonneg_left hBn.le hD
    _ ≤ 1 / 2 := hDε

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_FrozenOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniformly chosen scale at which every coefficient in an elliptic
Hölder family becomes an absorbable boundary-preserving perturbation. -/

noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem nondivergenceOperator_congr_at {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (h : A x = B x) :
    nondivergenceOperator A u x = nondivergenceOperator B u x := by
  simp only [nondivergenceOperator, h]

theorem exists_uniform_boundary_frozen_data {m : ℕ} {α ell Λ N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α),
      ‖A‖ ≤ N → ∀ (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      Nonempty (BoundaryFrozenData A x₀ k r P ell Λ) := by
  let N' := ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N
  have hN' : 0 ≤ N' := by dsimp only [N'] <;> positivity
  obtain ⟨r, hr, hrρ, hfreeze⟩ := exists_uniform_absorbable_halfspace_freezing
    (m := m) hα hα1 hN' hP hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hAn x₀ k hA hlower hupper
  obtain ⟨L, Q, c, hc, hnormal, hLn, hLin, hzero, hnorm, heq⟩ :=
    exists_boundary_normalized_holder_field hα.le hell hΛ hN A hAn x₀ k hA hlower hupper
  let A' := normalizedHolderCoefficient hα.le A x₀ L.toContinuousLinearMap Q
  obtain ⟨B, hBn, hBsmall, hBval, hBs⟩ := hfreeze A' hnorm hzero
  refine ⟨⟨L, B, c, hc, hnormal, hLn, hLin, hBn, hBsmall, hBs, ?_⟩⟩
  intro u hu x hx
  let w := fun y => u (x₀ + L y)
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_const.add L.contDiff)
  have hd := nondivergence_dilate (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w hw 0 x r
  simp only [zero_add] at hd
  calc
    _ = nondivergenceOperator (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value A' (r • y)) (fun y => w (r • y)) x :=
      nondivergenceOperator_congr_at _ _ _ x (hBval x hx)
    _ = r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w (r • x) := hd
    _ = _ := by rw [heq u hu]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_AffineDrift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

theorem norm_affineDriftHolder_le (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) :
    ‖affineDriftHolder hα b x₀ T c‖ ≤
      |c| * ‖T.symm.toContinuousLinearMap‖ *
        (1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖ := by
  change ‖c • OAI.Analysis.Normed.Function.Holder.HolderMap.map T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ‖holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ _) (abs_nonneg _)
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ((1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖)) := by
      gcongr
      exact OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα b x₀ T.toContinuousLinearMap
    _ = _ := by ring

theorem affineDriftHolder_derivative (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    fderiv ℝ (fun y => u (x₀ + T y)) x
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x) =
      c * fderiv ℝ u (x₀ + T x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := by
  rw [affineDriftHolder_value]
  have hd : fderiv ℝ (fun y => u (x₀ + T y)) x =
      (fderiv ℝ u (x₀ + T x)).comp T.toContinuousLinearMap :=
    OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u hu x₀ x T.toContinuousLinearMap
  rw [hd]
  change fderiv ℝ u (x₀ + T x) (T (c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)))) = _
  simp only [map_smul, T.apply_symm_apply, smul_eq_mul]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_AffineBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_scaled_affine_forcing_le {α r N : ℝ} (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrone : r ≤ 1) (_ : 0 ≤ N)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x₀ : E) (T : E →L[ℝ] E) (hT : ‖T‖ ≤ N) :
    ‖(r^2) • holderLinearAffinePullback hα F x₀ T‖ ≤ (1 + N^α) * ‖F‖ := by
  have hpull := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα F x₀ T
  have hr2 : |r^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((1 + N^α) * ‖F‖) := by
      apply mul_le_mul hr2 _ (norm_nonneg _) (by positivity)
      exact hpull.trans (by gcongr)
    _ = _ := one_mul _

theorem norm_scaled_affine_drift_le {α r N J Nb : ℝ} (hα : 0 ≤ α)
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (_ : 0 ≤ Nb)
    (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α) (hb : ‖b‖ ≤ Nb) (x₀ : E) (T : E ≃L[ℝ] E)
    (hT : ‖T.toContinuousLinearMap‖ ≤ N) (hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J) :
    ‖affineDriftHolder hα b x₀ T (r^2)‖ ≤ r^2 * J * (1 + N^α) * Nb := by
  apply (norm_affineDriftHolder_le hα b x₀ T (r^2)).trans
  rw [abs_of_nonneg (sq_nonneg r)]
  gcongr

theorem schauder_pullback_constant_bound {K Q D ε H M F F' : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hF : 0 ≤ F) (hF' : F' ≤ Q*F) :
    K * ((ε/(K+1))*H + D*(F'+M)) ≤ ε*H + ((K+1)*D*(Q+1))*(F+M) := by
  have hKe : K * (ε/(K+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hforcing : K*D*(F'+M) ≤ ((K+1)*D*(Q+1))*(F+M) := by
    calc
      _ ≤ K*D*(Q*F+M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (K+1)*D*(Q*F+M) := by gcongr; linarith
      _ ≤ (K+1)*D*((Q+1)*(F+M)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hKe hH]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffOperators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded cutoff operators on the lower-order Hölder jets, independent of the unknown Hessian. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoffValueOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffValueOperator hα hα1 A χ hχ hχc U) x =
      ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value U x) := by
  simp [cutoffValueOperator]

theorem cutoffGradientOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffGradientOperator hα hα1 A χ hχ hχc V) x =
      ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (fderiv ℝ χ x (EuclideanSpace.single i 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single j 1) +
         fderiv ℝ χ x (EuclideanSpace.single j 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single i 1)) := by
  simp [cutoffGradientOperator, mul_add]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_JetForcing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The localized right-hand side is bounded by the lower-order Hölder jets. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoffJetForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x =
      χ x * OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value U x * fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ χ x (EuclideanSpace.single i 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single j 1) +
          OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single i 1) * fderiv ℝ χ x (EuclideanSpace.single j 1)) := by
  simp only [cutoffJetForcing, OAI.Analysis.Normed.Function.Holder.HolderMap.value_add, BoundedContinuousFunction.add_apply,
    holderMultiply_value, compactC1Holder_value, cutoffValueOperator_value, cutoffGradientOperator_value]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_UniformCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cutoff operators depend bounded-linearly on the coefficient field. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformScalarHolderNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformScalarHolderNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientHolderNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientHolderNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixHolderNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformScalarOperatorNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientOperatorNS
theorem cutoffValueCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffValueCoefficientOperator hα hα1 χ hχ hχc A = cutoffValueOperator hα hα1 A χ hχ hχc := by
  simp [cutoffValueCoefficientOperator, cutoffValueOperator, holderMultiply, matrixEntryHolder]

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientNS
theorem cutoffGradientCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffGradientCoefficientOperator hα hα1 χ hχ hχc A = cutoffGradientOperator hα hα1 A χ hχ hχc := by
  simp [cutoffGradientCoefficientOperator, cutoffGradientOperator, holderMultiply, matrixEntryHolder]

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixHolderNG
theorem cutoffJetForcing_uniform_bound {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C > 0, ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
      (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      ‖cutoffJetForcing hα hα1 A χ hχ hχc F U V‖ ≤
        C * (‖F‖ + ‖A‖ * (‖U‖ + ‖V‖)) := by
  let T := holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1)
  let S := cutoffValueCoefficientOperator hα hα1 χ hχ hχc
  let P := cutoffGradientCoefficientOperator hα hα1 χ hχ hχc
  let C := ‖T‖ + ‖S‖ + ‖P‖ + 1
  have hC : 0 < C := by dsimp only [C] <;> positivity
  have ht : ‖T‖ ≤ C := by dsimp only [C] <;> linarith [norm_nonneg S, norm_nonneg P]
  have hs : ‖S‖ ≤ C := by dsimp only [C] <;> linarith [norm_nonneg T, norm_nonneg P]
  have hp : ‖P‖ ≤ C := by dsimp only [C] <;> linarith [norm_nonneg T, norm_nonneg S]
  refine ⟨C, hC, ?_⟩
  intro A F U V
  have hv : ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ ≤ C * ‖A‖ * ‖U‖ := by
    rw [← cutoffValueCoefficientOperator_apply]
    exact ((S A).le_opNorm U).trans (mul_le_mul_of_nonneg_right
      ((S.le_opNorm A).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg A))) (norm_nonneg U))
  have hg : ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ ≤ C * ‖A‖ * ‖V‖ := by
    rw [← cutoffGradientCoefficientOperator_apply]
    exact ((P A).le_opNorm V).trans (mul_le_mul_of_nonneg_right
      ((P.le_opNorm A).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg A))) (norm_nonneg V))
  have hf : ‖T F‖ ≤ C * ‖F‖ := (T.le_opNorm F).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg F))
  calc
    _ ≤ ‖T F‖ + ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ +
        ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖F‖ + C * ‖A‖ * ‖U‖ + C * ‖A‖ * ‖V‖ := add_le_add (add_le_add hf hv) hg
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_CutoffEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cutoff equation only uses the jets at the evaluation point. In particular,
arbitrary extensions across the flat boundary do not alter it on the halfspace. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoffJetForcing_equation_at {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m))
    (hU : OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) (hV : OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : χ x ≠ 0 → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (fun y => χ y * u y) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x := by
  rw [nondivergence_cutoff (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) χ u (hχ.of_le (by norm_num)) hu,
    cutoffJetForcing_value]
  simp only [hU, hV, cutoffCommutatorEntry]
  congr 1
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [heq hx]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Absorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Absorption of a small Hölder error without assuming an attained seminorm. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem geometric_holder_absorption {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (s : Set E) (α M H₀ : ℝ) (hM : 0 ≤ M) (hH₀ : 0 ≤ H₀)
    (h₀ : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H₀ * ‖x - y‖ ^ α)
    (hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (M + H / 2) * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (2 * M) * ‖x - y‖ ^ α := by
  have hn (n : ℕ) : ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - f y‖ ≤ (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α := by
    induction n with
    | zero =>
      intro x hx y hy
      apply (h₀ x hx y hy).trans
      exact mul_le_mul_of_nonneg_right (by norm_num <;> linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    | succ n ih =>
      have hh := hstep (2 * M + (1 / 2 : ℝ) ^ n * H₀) (by positivity) ih
      have he : M + (2 * M + (1 / 2 : ℝ) ^ n * H₀) / 2 =
          2 * M + (1 / 2 : ℝ) ^ (n + 1) * H₀ := by rw [pow_succ]; ring
      simpa only [he] using hh
  intro x hx y hy
  have ht : Tendsto (fun n : ℕ => (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α)
      atTop (𝓝 ((2 * M) * ‖x - y‖ ^ α)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa using (tendsto_const_nhds.add (hp.mul_const H₀)).mul_const (‖x - y‖ ^ α)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hn n x hx y hy)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Perturbation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The coefficient error on a halfspace is controlled by the genuine Hessian. -/

noncomputable section
open Set Laplacian
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem matrix_hessian_contraction_sub_le {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (H K : EuclideanHessian m) :
    |matrixHessianFunctional A H - matrixHessianFunctional B K| ≤
      (m : ℝ) * m * (‖A‖ * ‖H - K‖ + ‖A - B‖ * ‖K‖) := by
  have he : matrixHessianFunctional A H - matrixHessianFunctional B K =
      matrixHessianFunctional A (H - K) + matrixHessianFunctional (A - B) K := by
    change (matrixHessianFunctionalCLM m A) H - (matrixHessianFunctionalCLM m B) K =
      (matrixHessianFunctionalCLM m A) (H - K) + (matrixHessianFunctionalCLM m (A - B)) K
    simp only [map_sub, sub_apply]
    ring
  have h₁ : |matrixHessianFunctional A (H - K)| ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ := by
    exact ((matrixHessianFunctional A).le_opNorm (H - K)).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le A) (norm_nonneg _))
  have h₂ : |matrixHessianFunctional (A - B) K| ≤ (m : ℝ) * m * ‖A - B‖ * ‖K‖ := by
    exact ((matrixHessianFunctional (A - B)).le_opNorm K).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le _) (norm_nonneg _))
  rw [he]
  calc
    _ ≤ |matrixHessianFunctional A (H - K)| + |matrixHessianFunctional (A - B) K| := abs_add_le _ _
    _ ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ + (m : ℝ) * m * ‖A - B‖ * ‖K‖ := add_le_add h₁ h₂
    _ = _ := by ring

theorem laplacian_perturbation_holder_on {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (s : Set (EuclideanSpace ℝ (Fin m)))
    {α θ M H K F : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (_ : 0 ≤ H) (_ : 0 ≤ K)
    (hclose : ∀ x ∈ s, ‖B x‖ ≤ θ)
    (hB : ∀ x ∈ s, ∀ y ∈ s, ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hDu : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hHu : ∀ x ∈ s, ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (hLu : ∀ x ∈ s, ∀ y ∈ s,
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, |laplacian u x - laplacian u y| ≤
      (F + (m : ℝ) * m * (θ * H + M * K)) * ‖x - y‖ ^ α := by
  have he (x) : laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x =
      matrixHessianFunctional (B x) (fderiv ℝ (fderiv ℝ u) x) := by
    rw [laplacian_sub_nondivergenceOperator, matrixHessianFunctional_apply]
    congr 1
    ext i
    congr 1
    ext j
    simp only [Matrix.sub_apply, Matrix.one_apply]
    ring
  intro x hx y hy
  have hb := matrix_hessian_contraction_sub_le (B x) (B y)
    (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
  have hprod₁ := mul_le_mul (hclose x hx) (hHu x hx y hy) (norm_nonneg _) hθ
  have hprod₂ := mul_le_mul (hB x hx y hy) (hDu y hy) (norm_nonneg _)
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
  have herr : |(laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
      (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)| ≤
      (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := by
    rw [he, he]
    apply hb.trans
    calc
      _ ≤ (m : ℝ) * m * (θ * (H * ‖x - y‖ ^ α) + (M * ‖x - y‖ ^ α) * K) :=
        mul_le_mul_of_nonneg_left (add_le_add hprod₁ hprod₂) (by positivity)
      _ = _ := by ring
  have hid : laplacian u x - laplacian u y =
      (nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y) +
      ((laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
        (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add (hLu x hx y hy) herr).trans_eq (by ring))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SmallCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From the flat Poisson estimate to a genuinely uniform small-coefficient estimate. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundaryFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundarySecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundarySecondSpace
theorem halfspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, 0 ≤ x k → ‖B x‖ ≤ θ)
    (hB : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hLu : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian u x - laplacian u y| ≤ K * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * K * ‖x - y‖ ^ α)
    (hsmall : C * (m : ℝ) * m * (θ + M * (2 * R + 1) ^ α) ≤ 1 / 2) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * C * F * ‖x - y‖ ^ α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) {x | 0 ≤ x k}
    α (C * F) H₀ (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ (C * F + H / 2) * ‖x - y‖ ^ α := by
    intro H hH hh
    have hsup := halfspace_hessian_bound_of_support k u hR hα hH hs hh
    have hforce := laplacian_perturbation_holder_on B u {x | 0 ≤ x k}
      hθ hM hH (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      hclose hB hsup hh hLu
    have hest := hPoisson (F + (m : ℝ) * m * (θ * H + M * (H * (2 * R + 1) ^ α)))
      (by positivity) hforce
    intro x hx y hy
    apply (hest x hx y hy).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x hx y hy
  simpa only [mul_assoc] using hfinal hstep x hx y hy

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_CutoffEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localizing the halfspace Poisson estimate before coefficient freezing.
The Poisson premise is an explicit intermediate input, separated from the
algebraic cutoff and perturbation steps. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem halfspace_cutoff_estimate_of_poisson {m : ℕ} (k : Fin m) {α R P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (hPoisson : ∀ v : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ closedBall 0 R → (∀ x, x k = 0 → v x = 0) →
      ∀ H, 0 ≤ H →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian v x - laplacian v y| ≤ H * ‖x - y‖ ^ α) →
        ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ P * H * ‖x - y‖ ^ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x, x k = 0 → u x = 0)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x)
    (hV : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
    let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
        fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by
    funext y
    rfl
  have hactual (x) (hx : 0 ≤ x k) :
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z * u z) x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα hα1 A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x hx) (hV x hx) (fun hne => by rw [hAval]; exact heq x hx hne)
  have hs : tsupport (fun z => χ z * u z) ⊆ closedBall 0 R :=
    tsupport_mul_subset_left.trans hχR
  apply halfspace_small_coefficients k (fun z => χ z * u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα hα1 hP (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · intro x _
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B x
  · intro x _ y _
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x hx y hy
    rw [hactual x hx, hactual y hy]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · exact hPoisson _ (hχ.mul hu) hs (fun x hx => by simp only [hz x hx, mul_zero])
  · nlinarith only [hsmall]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftFirst
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem regularizedBoundaryLift_quadratic {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0)
    (y : EuclideanSpace ℝ (Fin m)) :
    |regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y| ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
  have hi : |inner ℝ e y| ≤ ‖y - x‖ := by
    simpa only [inner_sub_right, hx, sub_zero, he, one_mul] using
      abs_real_inner_le_norm e (y - x)
  have hi2 : (inner ℝ e y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hi hi (abs_nonneg (inner ℝ e y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (inner ℝ e y)]
  change |(inner ℝ e y) ^ 2 / 2 * regularizedTrace _ _ _| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ ((inner ℝ e y) ^ 2 / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_left (norm_regularizedTrace_le h _ _)
        (div_nonneg (sq_nonneg _) (by norm_num))
    _ ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi2 (norm_nonneg h)]

/-- The regularized lift has its prescribed zero first jet on the boundary,
despite the datum being only Hölder continuous. -/
theorem hasFDerivAt_regularizedBoundaryLift_boundary {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    HasFDerivAt (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := ‖h‖ / 2) (by norm_num)
  filter_upwards with y
  simpa only [regularizedBoundaryLift_zero e _ hx, sub_zero, zero_apply,
    Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    regularizedBoundaryLift_quadratic e he h hx y

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRaw
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem fderiv_fderiv_regularizedBoundaryLift_boundary (hα : 0 < α)
    (e : E) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E)
    (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  obtain ⟨a, ha, hb⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  change liftSecondJet (innerSL ℝ e) a.s a.D a.DD x = _
  rw [liftSecondJet_boundary _ _ _ _ hx]
  have hs := eq_boundary_of_scale_error (innerSL ℝ e) a.s a.b hα a.error hx
  rw [hs, hb]
  simp only [normalProjection, hx, zero_smul, sub_zero]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.boundedLiftOpen
theorem boundaryLiftCLM_value (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLiftCLM hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  boundaryLift_value hα hαone e he hR h x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem compactBoundaryLift_zero (e : E) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (x : E) (hx : inner ℝ e x = 0) : compactBoundaryLift e R h x = 0 := by
  simp only [compactBoundaryLift, regularizedBoundaryLift_zero e _ hx, mul_zero]

theorem fderiv_compactBoundaryLift_zero (e : E) (he : ‖e‖ = 1) (R : ℝ)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) (hx : inner ℝ e x = 0) :
    fderiv ℝ (compactBoundaryLift e R h) x = 0 := by
  have hf := hasFDerivAt_regularizedBoundaryLift_boundary e he h hx
  have hp := ((contDiff_radialCutoff R).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt.mul hf
  change fderiv ℝ (radialCutoff R * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) x = 0
  simpa only [regularizedBoundaryLift_zero e _ hx, zero_smul, smul_zero, add_zero] using hp.fderiv

theorem hessian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (x : E) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      (radialCutoff R x * OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  have hf := (hasFDerivAt_regularizedBoundaryLift_boundary e he h hx).fderiv
  have hh := OAI.Analysis.PDE.Nonlinear.cutoff_hessian (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (by norm_num))
    (contDiff_regularizedBoundaryLift hα hαone e he h) x
  change fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff R y *
    regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y)) x = _
  rw [hh, fderiv_fderiv_regularizedBoundaryLift_boundary hα e he h x hx]
  ext v w
  simp [OAI.Analysis.PDE.Nonlinear.cutoffCommutator, regularizedBoundaryLift_zero e _ hx, hf,
    smul_eq_mul, mul_assoc]

theorem hessian_compactBoundaryLift_supported_boundary (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : E) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  rw [hessian_compactBoundaryLift_boundary hα hαone e he R h x hx]
  by_cases hxr : ‖x‖ ≤ R
  · rw [radialCutoff_one hR hxr, one_mul]
  · rw [hs x (lt_of_not_ge hxr), mul_zero]

theorem laplacian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (k : Fin m) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : E) (hx : x k = 0) :
    laplacian (compactBoundaryLift (EuclideanSpace.single k 1) R h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x := by
  have hinner : inner ℝ (EuclideanSpace.single k 1) x = 0 := by
    simpa [EuclideanSpace.inner_single_left] using hx
  rw [laplacian_eq_normal_boundary k _
    (contDiff_compactBoundaryLift hα hαone _ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) R h)
    (fun y hy ↦ compactBoundaryLift_zero _ R h y (by simpa [EuclideanSpace.inner_single_left] using hy)) x hx]
  rw [hessian_compactBoundaryLift_supported_boundary hα hαone _ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hR h hs x hinner]
  simp [ContinuousLinearMap.smulRight_apply]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_Lift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A genuine compactly supported C²,α normal-jet lift of Hölder boundary data.
Its value and full gradient vanish at the boundary, and its normal-normal
second derivative (equivalently, its Laplacian there) is the prescribed datum. -/
theorem exists_boundary_jet_lift (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : GlobalC2Holder m α,
        ‖W‖ ≤ C * ‖h‖ ∧ HasCompactSupport (OAI.Analysis.Normed.Function.Holder.fullValue W) ∧
        (∀ x, 2 * R ≤ ‖x‖ → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W) x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W)) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x, x k = 0 → laplacian (OAI.Analysis.Normed.Function.Holder.fullValue W) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) := by
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := boundaryLiftCLM hα hαone e he hR
  refine ⟨‖T‖ + 1, by positivity, ?_⟩
  intro h hs
  have hvalue : OAI.Analysis.Normed.Function.Holder.fullValue (T h) = compactBoundaryLift e R h := by
    funext x
    exact boundaryLiftCLM_value hα hαone e he hR h x
  refine ⟨T h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · rw [hvalue]
    exact hasCompactSupport_compactBoundaryLift e hR h
  · intro x hx
    rw [hvalue]
    simp only [compactBoundaryLift, radialCutoff_zero hR hx, zero_mul]
  · intro x hx
    rw [hvalue]
    exact compactBoundaryLift_zero e R h x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue]
    exact fderiv_compactBoundaryLift_zero e he R h x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue, hessian_compactBoundaryLift_supported_boundary hα hαone e he hR h hs x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)]
    simp [e, ContinuousLinearMap.smulRight_apply]
  · intro x hx
    rw [hvalue]
    exact laplacian_compactBoundaryLift_boundary hα hαone k hR h hs x hx

attribute [local instance] OAI.Analysis.PDE.Schauder.liftFinalFirstSpace
theorem exists_boundary_jet_lift_function (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : E → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  obtain ⟨C, hC, hlift⟩ := exists_boundary_jet_lift k hα hαone hR
  refine ⟨C, hC, ?_⟩
  intro h hs
  obtain ⟨W, hnorm, hc, _, hzero, hfirst, _, hlap⟩ := hlift h hs
  refine ⟨OAI.Analysis.Normed.Function.Holder.fullValue W, OAI.Analysis.Normed.Function.Holder.contDiff_fullValue W, hc, hzero, hfirst, hlap, ?_⟩
  intro x y
  exact (OAI.Analysis.Normed.Function.Holder.fullValue_second_holder W x y).trans (by
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_EvenExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Even reflection is a norm-preserving fold onto the closed halfspace. -/

noncomputable section
open Set InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem normalFold_nonneg (e x : E) (he : ‖e‖ = 1) : 0 ≤ inner ℝ e (normalFold e x) := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [normalFold, hx]
  · simp only [normalFold, ite_eq_right hx, inner_normalReflection e x he]
    linarith

omit [FiniteDimensional ℝ E] in
theorem norm_normalFold (e x : E) : ‖normalFold e x‖ = ‖x‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> simp [normalFold, hx]

omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalReflection_le (e x y : E) (he : ‖e‖ = 1)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    ‖x - normalReflection e y‖ ≤ ‖x - y‖ := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have heq : ‖x - normalReflection e y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * inner ℝ e x * inner ℝ e y := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, normalReflection_apply e y he]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm x e, real_inner_comm y e]
    ring
  have hp := mul_nonpos_of_nonneg_of_nonpos hx hy
  nlinarith [norm_nonneg (x - normalReflection e y), norm_nonneg (x - y)]

omit [FiniteDimensional ℝ E] in
theorem normalFold_norm_sub_le (e x y : E) (he : ‖e‖ = 1) :
    ‖normalFold e x - normalFold e y‖ ≤ ‖x - y‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp [normalFold, hx, hy]
  · simpa only [normalFold, ite_eq_left hx, ite_eq_right hy] using
      norm_sub_normalReflection_le e x y he hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [normalFold, ite_eq_right hx, ite_eq_left hy, norm_sub_rev] using
      norm_sub_normalReflection_le e y x he hy (le_of_lt (lt_of_not_ge hx))
  · simp only [normalFold, ite_eq_right hx, ite_eq_right hy, ← map_sub, (normalReflection e).norm_map, le_refl]

omit [FiniteDimensional ℝ E] in
theorem normalFold_lipschitz (e : E) (he : ‖e‖ = 1) : LipschitzWith 1 (normalFold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using normalFold_norm_sub_le e x y he

omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |f (normalFold e x) - f (normalFold e y)| ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_EvenHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A compactly supported halfspace Hölder datum has a global extension with an
explicit norm bound. The exponent and the Hölder constant are preserved. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_norm_le (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    ‖f (normalFold e x)‖ ≤ H * (2 * R + 1) ^ α := by
  by_cases hx : R < ‖x‖
  · rw [hs _ (by simpa only [norm_normalFold] using hx), norm_zero]
    positivity
  have hxR : ‖normalFold e x‖ ≤ R := by simpa only [norm_normalFold] using le_of_not_gt hx
  let z := (R + 1) • e
  have hnz : ‖z‖ = R + 1 := by
    simp only [z, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  have hz : 0 ≤ inner ℝ e z := by
    simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  have hzero : f z = 0 := hs z (by rw [hnz]; linarith)
  have hd : ‖normalFold e x - z‖ ≤ 2 * R + 1 :=
    (norm_sub_le _ _).trans (by rw [hnz]; linarith)
  have h := hh _ (normalFold_nonneg e x he) z hz
  rw [hzero, sub_zero, ← Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hα) hH)

omit [FiniteDimensional ℝ E] in
theorem exists_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    (hf : Continuous f) {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = f x) ∧
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = 0) ∧
      ‖F‖ ≤ (1 + (2 * R + 1) ^ α) * H := by
  let U := H * (2 * R + 1) ^ α
  have hU : 0 ≤ U := mul_nonneg hH (Real.rpow_nonneg (by linarith) _)
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ U :=
    evenNormalExtension_norm_le e he f hR hα hH hs hh
  let V : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) U hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs,
      dist_eq_norm] using evenNormalExtension_holder e he f hα hH hh x y
  let F := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, ite_eq_left hx]
  · intro x hx
    change f (normalFold e x) = 0
    exact hs _ (by simpa only [norm_normalFold] using hx)
  · have hnV : ‖V‖ ≤ U :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hU hsup
    calc
      ‖F‖ ≤ max ‖V‖ H := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV
      _ ≤ max U H := max_le_max hnV le_rfl
      _ ≤ U + H := max_le (le_add_of_nonneg_right hH) (le_add_of_nonneg_left hU)
      _ = (1 + (2 * R + 1) ^ α) * H := by dsimp [U] <;> ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SchauderLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reduction of the full flat-boundary estimate to an actual boundary jet lifting. -/

noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_holder_of_hessian_holder {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α H : ℝ}
    (x y : EuclideanSpace ℝ (Fin m))
    (hh : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) :
    |laplacian u x - laplacian u y| ≤ (m : ℝ) * H * ‖x - y‖ ^ α := by
  simp only [laplacian_coordinate, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, H * ‖x - y‖ ^ α := by
      apply Finset.sum_le_sum
      intro i _
      exact (euclidean_bilinear_entry_le_norm
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i i).trans hh
    _ = _ := by simp <;> ring

theorem halfspace_schauder_from_lift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u W : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 W → HasCompactSupport u → HasCompactSupport W →
      (∀ x, x k = 0 → u x = 0) → (∀ x, x k = 0 → W x = 0) →
      (∀ x, x k = 0 → laplacian W x = laplacian u x) →
      ∀ H L, 0 ≤ H → 0 ≤ L →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ L * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (C * (H + m * L) + L) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := halfspace_schauder_zero_trace_forcing hm k hα hα1
  refine ⟨C, hC, ?_⟩
  intro u W hu hW huc hWc hzero hWzero hmatch H L hH hL hHolder hWHolder x hx y hy
  let v := fun z => u z - W z
  have hv : ContDiff ℝ 2 v := hu.sub hW
  have hvc : HasCompactSupport v := huc.sub hWc
  have hlap (z) : laplacian v z = laplacian u z - laplacian W z :=
    hu.contDiffAt.laplacian_sub hW.contDiffAt
  have hz (z) (hz' : z k = 0) : v z = 0 := by simp [v, hzero z hz', hWzero z hz']
  have hlz (z) (hz' : z k = 0) : laplacian v z = 0 := by rw [hlap, hmatch z hz', sub_self]
  have hforce (a) (ha : 0 ≤ a k) (b) (hb' : 0 ≤ b k) :
      |laplacian v a - laplacian v b| ≤ (H + m * L) * ‖a - b‖ ^ α := by
    rw [hlap, hlap]
    calc
      _ = |(laplacian u a - laplacian u b) - (laplacian W a - laplacian W b)| := by congr 1; ring
      _ ≤ |laplacian u a - laplacian u b| + |laplacian W a - laplacian W b| := abs_sub _ _
      _ ≤ H * ‖a - b‖ ^ α + (m : ℝ) * L * ‖a - b‖ ^ α :=
        add_le_add (hHolder a ha b hb') (laplacian_holder_of_hessian_holder W a b (hWHolder a ha b hb'))
      _ = _ := by ring
  have hvHolder := hb v hv hvc hz hlz (H + m * L) (by positivity) hforce x hx y hy
  have heq : fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y =
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) +
      (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) := by
    rw [second_fderiv_sub u W hu hW, second_fderiv_sub u W hu hW]
    abel
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ := by
      simpa only using! norm_add_le
        (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
        (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y)
    _ ≤ C * (H + m * L) * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α :=
      add_le_add hvHolder (hWHolder x hx y hy)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Poisson
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The sharp, unconditional flat-boundary Poisson estimate. The forcing need
not vanish on the boundary: its actual Hölder trace is lifted first. -/

noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_zero_outside_support {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (hx : x ∉ tsupport u) :
    laplacian u x = 0 := by
  simp only [laplacian_coordinate, hessian_zero_outside_support u x hx,
    zero_apply, Finset.sum_const_zero]

theorem halfspace_poisson_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → tsupport u ⊆ closedBall 0 R →
      (∀ x, x k = 0 → u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * H * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hbase⟩ := halfspace_schauder_from_lift hm k hα hα1
  obtain ⟨C₁, hC₁, hlift⟩ := exists_boundary_jet_lift_function k hα hα1 hR
  let B := C₁ * (1 + (2 * R + 1) ^ α)
  have hB : 0 < B := by dsimp [B] <;> positivity
  refine ⟨C₀ * (1 + m * B) + B, by positivity, ?_⟩
  intro u hu hs hz H hH hh
  have huc : HasCompactSupport u :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset (isClosed_tsupport u) hs
  have hsLap (x) (hx : R < ‖x‖) : laplacian u x = 0 := by
    apply laplacian_zero_outside_support u x
    intro hxs
    have : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs hxs
    linarith
  obtain ⟨F, hF, hFs, hFn⟩ := exists_halfspace_holder_extension
    (EuclideanSpace.single k 1) (by simp) (laplacian u)
    (continuous_laplacian_of_two u hu) hR.le hα.le hH hsLap (by
      intro x hx y hy
      exact hh x (by simpa [EuclideanSpace.inner_single_left] using hx)
        y (by simpa [EuclideanSpace.inner_single_left] using hy))
  obtain ⟨W, hW, hWc, hWz, _, hWlap, hWh⟩ := hlift F hFs
  have hbound : C₁ * ‖F‖ ≤ B * H := by
    exact (mul_le_mul_of_nonneg_left hFn hC₁.le).trans_eq (by dsimp [B] <;> ring)
  have hWmatch (x) (hx : x k = 0) : laplacian W x = laplacian u x := by
    rw [hWlap x hx]
    exact hF x (by simp [EuclideanSpace.inner_single_left, hx])
  have hWH (x) (_hx : 0 ≤ x k) (y) (_hy : 0 ≤ y k) :
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ (B * H) * ‖x-y‖ ^ α :=
    (hWh x y).trans (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg _) _))
  intro x hx y hy
  have hb := hbase u W hu hW huc hWc hz hWz hWmatch H (B * H) hH (by positivity)
    hh hWH x hx y hy
  exact hb.trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_CutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Unconditional localized flat-boundary Schauder estimates for small
Hölder perturbations of the Laplacian. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem halfspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  obtain ⟨P, hP, hPoisson⟩ := halfspace_poisson_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  exact halfspace_cutoff_estimate_of_poisson k hα.le hα1.le hR.le hP.le χ hχ hχc hχR
    (fun v hv hs hz => hPoisson v (hv.of_le (by norm_num)) hs hz)
    B hsmall u hu hz F U V hU hV heq

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_HolderExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded Hölder extension of vector-valued halfspace data by normal folding. -/

noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
theorem normalFold_holder (e : E) (he : ‖e‖ = 1) (f : E → F)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) (x y : E) :
    ‖f (normalFold e x) - f (normalFold e y)‖ ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)

omit [FiniteDimensional ℝ E] in
theorem exists_bounded_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → F)
    (hf : Continuous f) {α H M : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ inner ℝ e x → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧
      ‖A‖ ≤ max M H := by
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ M := fun x => hbound _ (normalFold_nonneg e x he)
  let V : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) M hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, dist_eq_norm]
      using normalFold_holder e he f hα hH hh x y
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, ite_eq_left hx]
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV).trans
      (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM hsup) le_rfl)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceJetExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Coordinate form of the norm-controlled folding extension. -/
theorem exists_coordinate_halfspace_holder_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin m) (f : E → F) (hf : Continuous f) {H M : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ x k → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖f x - f y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧ ‖A‖ ≤ max M H := by
  have hn : ‖(EuclideanSpace.single k 1 : E)‖ = 1 := by simp
  obtain ⟨A, hA, hnorm⟩ := exists_bounded_halfspace_holder_extension
    (EuclideanSpace.single k 1) hn f hf hα hH hM
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hbound)
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hh)
  refine ⟨A, ?_, hnorm⟩
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hA

attribute [local instance] OAI.Analysis.PDE.Schauder.jetExtensionFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.jetExtensionFirstSpace
/-- The actual lower jets on a halfspace have global Hölder extensions with
arbitrarily small dependence on the top-order seminorm. Their behavior on
the opposite halfspace is constructed, not assumed. -/
theorem halfspace_lower_jet_holder_extensions (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : E → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε * H + B * M ∧ ‖V‖ ≤ ε * H + B * M := by
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B₀ + 1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hgrad, hvalue, hfirst⟩ := hinterp u hu huc H M hH hM hbound hh
  let D := ε * H + B₀ * M
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  obtain ⟨U, hU, hUn⟩ := exists_coordinate_halfspace_holder_extension k u hu.continuous
    hα.le hD hM (by simpa only [Real.norm_eq_abs] using hbound)
    (by simpa only [Real.norm_eq_abs] using hvalue)
  obtain ⟨V, hV, hVn⟩ := exists_coordinate_halfspace_holder_extension k (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)) hα.le hD hD hgrad hfirst
  have hDle : D ≤ ε * H + (B₀ + 1) * M := by dsimp [D] <;> nlinarith
  have hMle : M ≤ ε * H + (B₀ + 1) * M := by
    nlinarith [mul_nonneg hε.le hH, mul_nonneg hB₀.le hM]
  exact ⟨U, V, hU, hV, hUn.trans (max_le hMle hDle),
    hVn.trans (by simpa only [max_self] using hDle)⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_CutoffInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpMatrixSpace
/-- The lower-order cutoff errors are infinitesimal relative to the top
Hölder seminorm. The constant is uniform over a bounded set of coefficients,
and the lower-jet extensions are constructed from the actual solution. -/
theorem halfspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : E → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  obtain ⟨B, hB, hext⟩ := halfspace_lower_jet_holder_extensions k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D] <;> positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_LocalCutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.localCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.localCutoffMatrixSpace
/-- A local boundary estimate with an arbitrarily small top-order error.
No extensions of the solution jets or auxiliary forcing bounds are assumed. -/
theorem halfspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := halfspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc hz F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  intro x hx y hy
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp

  rw [hscale] at hmul
  exact (hloc x hx y hy).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))

/-- A larger cutoff leaves all derivatives unchanged where the smaller
cutoff is supported. This is the germ needed for nested localization. -/
theorem nested_cutoff_germ {χ η u : E → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    {x : E} (hx : χ x ≠ 0) : (fun y => η y * u y) =ᶠ[𝓝 x] u := by
  have hx' : x ∈ tsupport χ := subset_closure hx
  filter_upwards [hη x hx'] with y hy
  simp only [hy, one_mul]

theorem nested_cutoff_product {χ η u : E → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) :
    (fun x => χ x * (η x * u x)) = (fun x => χ x * u x) := by
  funext x
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [(nested_cutoff_germ hη hx).eq_of_nhds]

theorem nested_cutoff_operator {χ η u : E → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    (A : E → Matrix (Fin m) (Fin m) ℝ) {x : E} (hx : χ x ≠ 0) :
    nondivergenceOperator A (fun y => η y * u y) x = nondivergenceOperator A u x := by
  have h := ((nested_cutoff_germ (u := u) hη hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [nondivergenceOperator, h]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_NestedCutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.nestedCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.nestedCutoffMatrixSpace
/-- Nested localization: the equation and boundary condition are needed
only where the cutoffs live, and the top-order error uses the larger
cutoff. No bound on the solution outside that larger support is needed. -/
theorem halfspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : E → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwzero : ∀ x, x k = 0 → η x * u x = 0 := by
    intro x hx
    by_cases hn : η x = 0
    · simp only [hn, zero_mul]
    · simp only [hz x hx hn, mul_zero]
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hx hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hx hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right hwzero F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_DriftCutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.driftCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.driftCutoffMatrixSpace
/-- The nested boundary estimate absorbs a uniformly bounded Hölder drift.
The constant is chosen before the drift and solution, and no derivatives
of the drift are required. This is the first-order term created by a
nonlinear boundary chart. -/
theorem halfspace_nested_cutoff_schauder_with_drift (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α, ‖b‖ ≤ Nb →
      ∀ η : E → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N Nb ε hN hNb hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR N (ε / 2) hN (by positivity)
  let δ := ε / (2 * D₀ * (2 * Nb + 1))
  have hδ : 0 < δ := by dsimp only [δ] <;> positivity
  obtain ⟨K, hK, hinterp⟩ := halfspace_lower_jet_holder_extensions k hα hα1.le hδ
  let D := D₀ * (2 * Nb * K + 1)
  have hD : 0 < D := by dsimp only [D] <;> positivity
  have hDge : D₀ ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hNb hK.le]
  have hscaled : D₀ * (2 * Nb) * δ ≤ ε / 2 := by
    calc
      _ ≤ D₀ * (2 * Nb + 1) * δ := by gcongr; linarith
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp

  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨U, V, _, hV, _, hVnorm⟩ := hinterp (fun z => η z * u z)
    ((hη.mul hu).of_le (by norm_num)) hηc.mul_right H M hH hM hwbound hh
  let F' := F + OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b
  have hF' : ‖F'‖ ≤ ‖F‖ + 2 * Nb * (δ * H + K * M) := by
    calc
      _ ≤ ‖F‖ + ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b‖ := norm_add_le _ _
      _ ≤ ‖F‖ + 2 * ‖V‖ * ‖b‖ :=
        add_le_add (le_refl ‖F‖) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα.le V b)
      _ ≤ ‖F‖ + 2 * (δ * H + K * M) * Nb := by gcongr
      _ = _ := by ring
  have hF'eq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    intro x hx hn
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)
    rw [hV x hx, (nested_cutoff_germ (u := u) hηone hn).fderiv_eq (𝕜 := ℝ)]
    exact heq x hx hn
  have hout := hestimate B hsmall hBN η hη hηc hηone hηbound u hu hz
    F' H M hH hM hbound hh hF'eq
  have hbudget : ε / 2 * H + D₀ * (‖F'‖ + M) ≤ ε * H + D * (‖F‖ + M) := by
    calc
      _ ≤ ε / 2 * H + D₀ * (‖F‖ + 2 * Nb * (δ * H + K * M) + M) := by gcongr
      _ = (ε / 2 + D₀ * (2 * Nb) * δ) * H + D₀ * ‖F‖ + D * M := by
        dsimp only [D]
        ring
      _ ≤ ε * H + D * ‖F‖ + D * M := by gcongr; linarith
      _ = _ := by ring
  intro x hx y hy
  exact (hout x hx y hy).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_RadialDriftSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

private theorem boundary_nested_radial_cutoff_data {m : ℕ} :
    let E := EuclideanSpace ℝ (Fin m)
    let χ : E → ℝ := radialCutoff (1/8)
    let η : E → ℝ := radialCutoff (1/2)
    ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 1 ∧
    ContDiff ℝ 3 η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall 0 1 ∧
    (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds (by
      simpa only [mem_ball, dist_zero_right] using (show ‖x‖ < (1/2 : ℝ) by linarith))
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  exact ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩


theorem halfspace_radial_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ P > 0, ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
      ‖b‖ ≤ Nb →
      ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 u →
      (∀ x, ‖x‖ ≤ 1 → x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  obtain ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩ := boundary_nested_radial_cutoff_data (m := m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder_with_drift hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨P, hP, ?_⟩
  intro N Nb ε hN hNb hε
  obtain ⟨D, hD, hestimate⟩ := hlocal χ hχ hχc hχR N Nb ε hN hNb hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn u hu hz F H M hH hM hbound hh heq
  have hout := hestimate B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using hsmall)
    hBN b hbn η hη hηc hηone
    (fun x _ => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    u hu (by
      intro x hx hn
      exact hz x (by simpa only [mem_closedBall, dist_zero_right] using hηR (subset_closure hn)) hx)
    F H M hH hM (by
      intro x hx hxk
      exact hbound x (by simpa only [mem_closedBall, dist_zero_right] using hηR hx) hxk)
    hh (by
      intro x hx hn
      exact heq x (by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)) hx)
  intro x hx hxk y hy hyk
  have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
  have hxy := hout x hxk y hyk
  rw [hessian_radialCutoff_mul_eq u (by norm_num) x hxnorm,
    hessian_radialCutoff_mul_eq u (by norm_num) y hynorm] at hxy
  exact hxy

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_BoundaryDriftSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform flat-boundary estimates including a Hölder drift. The drift
is transported by the actual affine normalization and absorbed by lower-jet
interpolation. Constants are uniform over bounded coefficient families. -/

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem uniform_boundary_local_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_radial_schauder_with_drift hm k hα hα1
  let ρ' := min 1 (ρ / (Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q] <;> positivity
  let Nb' := r^2 * J * Q * Nb
  have hNb' : 0 ≤ Nb' := by dsimp only [Nb'] <;> positivity
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (‖I‖ + 1) Nb' ε' (by positivity) hNb' hε'
  let D := (K + 1) * D₀ * (Q + 1)
  have hD : 0 < D := by dsimp only [D] <;> positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, ⟨d.c, d.c_pos, d.normal⟩, d.norm_L, d.norm_inv, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hcoord (x : E) : (x₀ + d.L (r • x)) k = (r*d.c)*x k :=
    scaled_boundary_affine_coordinate k d.L x₀ hx₀ d.normal x
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  let b' := affineDriftHolder hα.le b x₀ T (r^2)
  have hbn' : ‖b'‖ ≤ Nb' :=
    norm_scaled_affine_drift_le hα.le (Real.sqrt_nonneg Λ) hJ hNb
      b hbn x₀ T hTnorm hTinv
  have hb := hestimate d.B d.small_B
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) b' hbn'
    v hv (by
      intro x hxR hx
      exact hz _ (hnear x hxR) (by rw [hcoord, hx, mul_zero]))
    F' H M hH hM (by
      intro x hxR hxk
      exact hbound _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hxk)) hh (by
      intro x hxR hx
      have hbval := affineDriftHolder_derivative hα.le b u (hu.differentiable (by norm_num)) x₀ T (r^2) x
      have hbval' : fderiv ℝ v x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b' x) =
          r^2 * fderiv ℝ u (x₀ + d.L (r • x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + d.L (r • x))) := by
        simpa only [v, b', hT] using hbval
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval, hbval',
        heq _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hx)]
      ring)
  have hsmall : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    simpa only [v, hT] using hb
  have hback := halfspace_hessian_holder_of_affine k u (hu.of_le (by norm_num)) T x₀ hx₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv (mul_pos hr d.c_pos) (by
      intro x
      rw [hT, d.normal]
      change d.c * (r * x k) = (r * d.c) * x k
      ring) hsmall
  intro x hx hxk y hy hyk
  apply (hback x hx hxk y hy hyk).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  exact schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn


end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_DriftJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem uniform_boundary_local_jet_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_local_schauder_with_drift hm k hα hα1 hell hΛ hN hNb hρ
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  let δ' := min δ ((1/4)/(J+1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos (by norm_num) (by positivity))
  refine ⟨r, hr, hrone, hrnear, δ', hδ', ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε hε
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_halfspace_local_lower_jets k hα hα1.le hJ hε
  let D := D₀ + D₁ + 1
  have hD : 0 < D := by dsimp only [D] <;> positivity
  have hD₀D : D₀ ≤ D := by dsimp only [D] <;> linarith
  have hD₁D : D₁ ≤ D := by dsimp only [D] <;> linarith
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, hLestimate⟩ :=
    hestimate A hAn x₀ hx₀ hA hlower hupper
  refine ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  have hhess := hLestimate b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv L hr.ne'
  have hT (x : E) : T x = L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le L hr hLi
  have hTnormal (x : E) : T x k = (r*c)*x k := by
    rw [hT, hnormal]
    change c*(r*x k) = (r*c)*x k
    ring
  have hcoord (x : E) : (x₀ + T x) k = (r*c)*x k := by
    simp only [PiLp.add_apply, hx₀, zero_add, hTnormal]
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + T x ∈ ball x₀ ρ := by
    rw [hT]
    exact scaled_boundary_affine_mem_ball L x₀ hr (Real.sqrt_nonneg Λ) hL hrnear x hx
  have houterbound : ∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z hzk
    by_cases hzR : ‖z‖ ≤ 1
    · have hvb := hbound _ (hnear z hzR) (by
        rw [hcoord]
        exact mul_nonneg (mul_nonneg hr.le hc.le) hzk)
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 :=
        radialCutoff_zero (by norm_num) (by linarith [not_le.mp hzR])
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTi (r*c) (mul_pos hr hc) hTnormal x₀ hx₀
    u (hu.of_le (by norm_num)) H M hH hM houterbound (by simpa only [hT] using hh)
  constructor
  · intro x hx hxk
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) :=
      (ball_subset_ball (min_le_right _ _)) hx
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx' hxk
    have hmore : D₁*M ≤ D*(‖F‖+M) :=
      (mul_le_mul_of_nonneg_right hD₁D hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  · intro x hx hxk y hy hyk
    have hx' : x ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hx
    have hy' : y ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hy
    apply (hhess x hx' hxk y hy' hyk).trans
    gcongr

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_ChartSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A fixed curved chart gives a uniform small-error Schauder estimate.
All global Hölder coefficient and forcing fields are constructed from
their physical-domain bounds; the error uses the original stored jets. -/
theorem boundary_chart_schauder (hm : 3 ≤ m) (k : Fin m)
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {Ω K : Set E} {hΩK : Ω ⊆ K}
    (himage : MapsTo G (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) K)
    (hinv : ∀ z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2),
      (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {C ell Λ N α : ℝ} (hC : 0 < C)
    (hDG : ‖fderiv ℝ G 0‖ ≤ C) (hDP : ‖fderiv ℝ P (G 0)‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : E → E →L[ℝ] E, Continuous A →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v : E, inner ℝ v (A x v) ≤ Λ * ‖v‖^2) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N * dist x y^α) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2), z k = 0 → u (G z) = 0) →
      ∀ (F : E → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
      (∀ x ∈ K, |F x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |F x-F y| ≤ B * dist x y^α) →
      (∀ x ∈ K, |u x| ≤ M) →
      (∀ x ∈ K, OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      SchauderJetBoundsOn (fun z => u (G z)) (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 δ)
        α (ε*‖U‖+D*(B+M)) := by
  let S := OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : E) (1/2)
  have hS0 : (0 : E) ∈ S := ⟨mem_closedBall_self (by norm_num), by simp⟩
  have hSc := OAI.Analysis.PDE.Elliptic.isCompact_closedCoordinateHalfPatch k (0 : E) (1/2)
  have hSv := OAI.Analysis.PDE.Elliptic.convex_closedCoordinateHalfPatch k (0 : E) (1/2)
  obtain ⟨CA, hCA, hfields⟩ := OAI.Analysis.PDE.Schauder.exists_chart_matrix_holder_fields G P hG
    (hP.of_le (by norm_num)) ⟨0, hS0⟩ hSc hSv (coordinate_half_patch_diameter k) hα.le hα1.le
  obtain ⟨CF, hCF, hforcing⟩ := exists_chart_raw_forcing_extension G
    (hG.of_le (by norm_num)) ⟨0, hS0⟩ hSc hSv hα
  let ell' := ell / C^2
  let Λ' := Λ * C^2
  have hell' : 0 < ell' := div_pos hell (sq_pos_of_pos hC)
  have hΛ' : 0 ≤ Λ' := mul_nonneg hΛ (sq_nonneg C)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell' hΛ'
      (mul_nonneg hCA.le hN) (mul_nonneg hCA.le hN) (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r * Real.sqrt Λ' < (1/2 : ℝ)/2 := by
    have hlt : r * (Real.sqrt Λ' + 1) < (1/8 : ℝ) :=
      (lt_div_iff₀ (by positivity)).mp hrnear
    nlinarith
  have himage' : MapsTo G ({x : E | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact himage ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := exists_uniform_halfspace_equiv_chart_hessian_bound
    k G hG (by norm_num : (0 : ℝ) < 1/2) hr (Real.sqrt_nonneg Λ') hrK
      himage' (hΩK := hΩK) hα.le hα1.le
  have hnear (z : E) (hz : z ∈ ball 0 (1/8)) (hzk : 0 ≤ z k) : z ∈ S := by
    exact ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hz), hzk⟩
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  let D := D₀*(CF+1)+1
  have hD : 0 < D := by dsimp only [D] <;> positivity
  refine ⟨D, hD, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hz F B M hB hM hFn hFh hun heq U hU0 hU1 hU2
  obtain ⟨A', b, hA'n, hbn, hA', hb⟩ := hfields A hA N hN
    (fun z hz => hAn (G z) (himage hz)) (by
      intro x hx y hy
      simpa only [dist_eq_norm] using hAh (G x) (himage hx) (G y) (himage hy))
  obtain ⟨F', hF', hF'n⟩ := hforcing K himage B hB F hFn hFh
  have h0K : G 0 ∈ K := himage hS0
  have hji := (OAI.Analysis.PDE.Elliptic.chart_jacobians_inverse
    (hP.differentiable (by norm_num) (G 0)) (hG.differentiable (by norm_num) 0) (hinv 0 hS0)).1
  have helliptic := chart_matrix_ellipticity (fderiv ℝ P (G 0)) (fderiv ℝ G 0) (A (G 0))
    hji (hAs _ h0K) hC hDP hDG hell hΛ (hAl _ h0K) (hAu _ h0K)
  rw [← hA' 0 hS0] at helliptic
  obtain ⟨L, hLplane, hL, hLi, hLestimate⟩ := hestimate A' hA'n 0 (by simp)
    helliptic.1 helliptic.2.1 helliptic.2.2
  have hcut := (hcutoff L hL hLplane u (hu.of_le (by norm_num)) U hU0 hU1 hU2).2
  have hw : ContDiff ℝ 3 (fun z => u (G z)) := hu.comp hG
  have hflat := hLestimate b hbn (fun z => u (G z)) hw
    (fun z hzn hzk => hz z (hnear z hzn hzk.ge) hzk) F' (CH*‖U‖) M
    (mul_nonneg hCH.le (norm_nonneg U)) hM
    (fun z hzn hzk => hun (G z) (himage (hnear z hzn hzk))) (by
      intro z hzn hzk
      have hzs := hnear z hzn hzk
      rw [OAI.Analysis.PDE.Schauder.chart_nondivergence_equation A G P u (hG.of_le (by norm_num))
        (hP.of_le (by norm_num)) (hu.of_le (by norm_num)) A' b z
        (hAs _ (himage hzs)) (hinv z hzs) (hA' z hzs) (hb z hzs),
        hF' z hzs, heq _ (himage hzs)]) (by simpa only [zero_add] using hcut)
  have hsmall : ε/(CH+1) * (CH*‖U‖) ≤ ε*‖U‖ := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ = (CH/(CH+1))*(ε*‖U‖) := by ring
      _ ≤ 1*(ε*‖U‖) := mul_le_mul_of_nonneg_right hc (mul_nonneg hε.le (norm_nonneg U))
      _ = _ := one_mul _
  have hforce : D₀*(‖F'‖+M) ≤ D*(B+M) := by
    have hbase : ‖F'‖+M ≤ (CF+1)*(B+M) := by nlinarith
    have hDbase : D₀*(CF+1) ≤ D := by dsimp only [D] <;> linarith
    exact (mul_le_mul_of_nonneg_left hbase hD₀.le).trans
      ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDbase (add_nonneg hB hM)))
  have htotal : ε/(CH+1)*(CH*‖U‖)+D₀*(‖F'‖+M) ≤ ε*‖U‖+D*(B+M) :=
    add_le_add hsmall hforce
  have hvalue : M ≤ ε*‖U‖+D*(B+M) := by
    have hD1 : 1 ≤ D := by
      have hp : 0 ≤ D₀*(CF+1) := mul_nonneg hD₀.le (by positivity)
      dsimp only [D]
      linarith
    nlinarith [mul_nonneg hε.le (norm_nonneg U)]
  have hδnear (z : E) (hzn : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (δ/2)) : z ∈ ball 0 δ :=
    (closedBall_subset_ball (by linarith)) hzn.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).1).trans hvalue
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).2.1).trans htotal
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).2.2).trans htotal
  · intro x hx y hy
    exact (hflat.2 x (hδnear x hx) hx.2 y (hδnear y hy) hy.2).trans
      (mul_le_mul_of_nonneg_right htotal (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_SchauderReturn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed local inverse chart returns the entire local Schauder jet
estimate to physical space. No convexity assumption is imposed on T. -/
theorem exists_chart_schauder_return_bound
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {D S T : Set E} (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S)
    (hinv : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, G (P y) = y)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn (fun z ↦ u (G z)) S α M → SchauderJetBoundsOn u T α (C*M) := by
  obtain ⟨C,hC,hcomp⟩ := exists_schauder_composition_bound P hP hDc hDv hSv hTD hPS hα hα1
  refine ⟨C,hC,?_⟩
  intro u hu M hM hb
  have hw : ContDiff ℝ 2 (fun z ↦ u (G z)) := hu.comp (hG.of_le (by norm_num))
  have hbound := hcomp (fun z ↦ u (G z)) hw M hM hb
  apply hbound.congr_germ
  intro x hx
  filter_upwards [hinv x hx] with y hy
  exact congrArg u hy

/-- Open-neighborhood form of the local inverse assumption. -/
theorem exists_chart_schauder_return_bound_of_open
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {D S T V : Set E} (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S) (hV : IsOpen V) (hTV : T ⊆ V)
    (hinv : ∀ x ∈ V, G (P x) = x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn (fun z ↦ u (G z)) S α M → SchauderJetBoundsOn u T α (C*M) := by
  apply exists_chart_schauder_return_bound G P hG hP hDc hDv hSv hTD hPS _ hα hα1
  intro x hx
  filter_upwards [hV.mem_nhds (hTV hx)] with y hy
  exact hinv y hy

/-- Physical closed-ball version, expanded into the four concrete bounds
used in the global Schauder assembly. The intersection with K need not be convex. -/
theorem exists_closedBall_chart_schauder_return_bound
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (a : E) (R : ℝ) {K S V : Set E} (hSv : Convex ℝ S)
    (hPS : MapsTo P (closedBall a R ∩ K) S) (hV : IsOpen V)
    (hTV : closedBall a R ∩ K ⊆ V) (hinv : ∀ x ∈ V, G (P x) = x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      (∀ z ∈ S, |u (G z)| ≤ M) →
      (∀ z ∈ S, ‖fderiv ℝ (fun y ↦ u (G y)) z‖ ≤ M) →
      (∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z‖ ≤ M) →
      (∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ u (G z))) y‖ ≤ M*‖x-y‖^α) →
      (∀ x ∈ closedBall a R ∩ K, |u x| ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ‖fderiv ℝ u x‖ ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ∀ y ∈ closedBall a R ∩ K,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ C*M*‖x-y‖^α) := by
  obtain ⟨C,hC,hreturn⟩ := exists_chart_schauder_return_bound_of_open G P hG hP
    (isCompact_closedBall a R) (convex_closedBall a R) hSv (fun _ hx ↦ hx.1)
    hPS hV hTV hinv hα hα1
  refine ⟨C,hC,?_⟩
  intro u hu M hM h0 h1 h2 hH
  have hh := hreturn u hu M hM ⟨h0,h1,h2,hH⟩
  exact ⟨hh.value,hh.first,hh.second,hh.second_holder⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DirichletCoordinateChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- A bounded normalized boundary chart with its positive side aligned
with any chosen coordinate halfspace. The orthogonal alignment preserves
the doubled chart ball, so all chart constants are fixed before the PDE
coefficients and solution are chosen. -/
theorem exists_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ 3 r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v, c, C₀, G₀, P₀, hv, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    exists_bounded_normalized_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ 3 G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ 3 P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁, hC₁, hB₁⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C₂, _, hB₂⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨c, max C₁ C₂, G, P, hc, hC₁.trans (le_max_left _ _), hG, hP, ?_, ?_⟩
  · simpa only [G, map_zero] using hGzero
  intro z hz
  have hzQ : Q z ∈ Metric.closedBall 0 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Q.norm_map] using hz
  have hch := hchart (Q z) hzQ
  have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
    have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
    filter_upwards [hh] with y hy
    change Q.symm (P₀ (G₀ (Q y))) = y
    change P₀ (G₀ (Q y)) = Q y at hy
    rw [hy, Q.symm_apply_apply]
  have hnormal : inner ℝ v (Q z) = z k := by
    rw [← hQ, Q.inner_map_map]
    change inner ℝ (EuclideanSpace.single k (1 : ℝ)) z = z k
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hB := hB₁ z hz
  have hBP := hB₂ (G z) ⟨z, hz, rfl⟩
  refine ⟨hch.1, hinv, ?_, hB.1.trans (le_max_left _ _),
    hB.2.1.trans (le_max_left _ _), hB.2.2.trans (le_max_left _ _),
    hBP.1.trans (le_max_right _ _)⟩
  exact hch.2.2.1.trans (congrArg (fun t : ℝ => -c * t) hnormal)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Coverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized IFT charts cover genuine physical neighborhoods, and
their inverse coordinates are Lipschitz there. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_PeriodicChartCoverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Physical neighborhoods covered by a fixed coordinate chart.  The
right-inverse identity is derived from the chart's left-inverse germ. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A left-inverse chart germ gives a genuine open physical neighborhood,
with inverse coordinates in any prescribed ball. -/
theorem exists_inverse_chart_neighborhood {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2

/-- The same fixed chart covers a physical closed ball and identifies the
sublevel side with the positive coordinate halfspace.  No inverse or coverage
assumption is added to the original left-inverse chart data. -/
theorem exists_coordinate_chart_coverage {m : ℕ} (k : Fin m)
    {P G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin m)} {r : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin m))] id)
    (hlevel : ∀ z ∈ Metric.closedBall 0 2, r (G z) - r a = -c * z k)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set (EuclideanSpace ℝ (Fin m)),
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      (∀ x ∈ V, r x = -c * (P x) k) ∧
      MapsTo P (Metric.closedBall a R ∩ {x | r x ≤ 0})
        (Metric.ball 0 δ ∩ {z | 0 ≤ z k}) := by
  obtain ⟨hPa, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    exists_inverse_chart_neighborhood hP hG hG0 hinv (lt_min hδ zero_lt_one)
  have hformula : ∀ x ∈ V, r x = -c * (P x) k := by
    intro x hx
    have hb : P x ∈ Metric.closedBall 0 2 := by
      have hsmall : ‖P x‖ < min δ 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hx
      have hnorm : ‖P x‖ ≤ 2 := by
        have := hsmall.trans_le (min_le_right δ 1)
        linarith
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    simpa only [hleft x hx, hra, sub_zero] using hlevel (P x) hb
  refine ⟨hPa, R, hR, V, hV, haV, hRV, hleft, hformula, ?_⟩
  intro x hx
  have hxV : x ∈ V := hRV hx.1
  refine ⟨?_, ?_⟩
  · exact Metric.ball_subset_ball (min_le_left δ 1) (hPV hxV)
  · change 0 ≤ (P x) k
    have hsub : r x ≤ 0 := hx.2
    rw [hformula x hxV] at hsub
    nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Pointwise
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- At a regular boundary point, the actual physical solution has a
uniform local Schauder estimate. The radius precedes the small error,
and all constants precede the coefficients, forcing, and solution. -/
theorem boundary_pointwise_schauder (hm : 3 ≤ m) (k : Fin m)
    (r : E → ℝ) (hr : ContDiff ℝ 3 r) (a : E)
    (hra : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {ell Λ N α : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : E → E →L[ℝ] E, Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : E, inner ℝ v (A x v) ≤ Λ * ‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N * dist x y^α) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : E → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B * dist x y^α) →
      (∀ x, r x ≤ 0 → |u x| ≤ M) →
      (∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      SchauderJetBoundsOn u (closedBall a δ ∩ {x | r x ≤ 0})
        α (ε*‖U‖+D*(B+M)) := by
  obtain ⟨c, C, G, P, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_coordinate_chart k hr a hreg isOpen_univ (mem_univ a)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have h0 : (0 : E) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  have hsmall (z : E) (hz : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) :
      z ∈ closedBall 0 2 := (closedBall_subset_closedBall (by norm_num)) hz.1
  have hlevel (z : E) (hz : z ∈ closedBall 0 2) : r (G z) = -c*z k := by
    simpa only [hra, sub_zero] using (hchart z hz).2.2.1
  have himage : MapsTo G (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) {x | r x ≤ 0} := by
    intro z hz
    change r (G z) ≤ 0
    rw [hlevel z (hsmall z hz)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hz.2
  obtain ⟨δ₀, hδ₀, hlocal⟩ := boundary_chart_schauder hm k G P hG hP
    (hΩK := hΩD) himage (fun z hz => (hchart z (hsmall z hz)).2.1)
    hCpos (hchart 0 h0).2.2.2.1 (hchart 0 h0).2.2.2.2.2.2
    hell hΛ hN hα hα1
  obtain ⟨_, δ, hδ, V, hV, _, hδV, hGP, _, hPS⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_coordinate_chart_coverage k hc hP hG hG0 (hchart 0 h0).2.1
      (fun z hz => (hchart z hz).2.2.1) hra hδ₀
  have hPSc : MapsTo P (closedBall a δ ∩ {x | r x ≤ 0})
      (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 δ₀) := by
    intro x hx
    exact ⟨ball_subset_closedBall (hPS hx).1, (hPS hx).2⟩
  obtain ⟨CR, hCR, hreturn⟩ := exists_closedBall_chart_schauder_return_bound G P hG hP a δ
    (OAI.Analysis.PDE.Elliptic.convex_closedCoordinateHalfPatch k 0 δ₀) hPSc hV (fun x hx => hδV hx.1) hGP hα.le hα1.le
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D, hD, hestimate⟩ := hlocal (ε/(CR+1)) (div_pos hε (by positivity))
  refine ⟨CR*D, mul_pos hCR hD, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hu0 F B M hB hM hFn hFh hun heq U hU0 hU1 hU2
  have hzero (z : E) (hz : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) (hzk : z k = 0) :
      u (G z) = 0 := by
    apply hu0
    rw [hlevel z (hsmall z hz), hzk, mul_zero]
  have hb := hestimate A hA hAs hAl hAu hAn hAh u hu hzero F B M hB hM
    hFn hFh hun heq U hU0 hU1 hU2
  have hbound : 0 ≤ ε/(CR+1)*‖U‖+D*(B+M) := by positivity
  obtain ⟨h0, h1, h2, hH⟩ := hreturn u (hu.of_le (by norm_num)) _ hbound
    hb.value hb.first hb.second hb.second_holder
  have hback : SchauderJetBoundsOn u (closedBall a δ ∩ {x | r x ≤ 0}) α
      (CR*(ε/(CR+1)*‖U‖+D*(B+M))) := ⟨h0, h1, h2, hH⟩
  apply hback.mono_bound
  have hcsmall : CR/(CR+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hsmall' := mul_le_mul_of_nonneg_right hcsmall (mul_nonneg hε.le (norm_nonneg U))
  calc
    _ = (CR/(CR+1))*(ε*‖U‖)+(CR*D)*(B+M) := by ring
    _ ≤ ε*‖U‖+(CR*D)*(B+M) :=
      add_le_add (by simpa only [one_mul] using hsmall') le_rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_InteriorPointwiseFields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded Hölder datum on a closed ball has a global representative
with the same norm bound. Continuity is derived from the Hölder estimate. -/
theorem exists_closedBall_holder_field (x₀ : E) {ρ α N : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : 0 ≤ N) (f : E → F)
    (hn : ∀ x ∈ closedBall x₀ ρ, ‖f x‖ ≤ N)
    (hh : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖f x - f y‖ ≤ N * ‖x-y‖^α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x ∈ closedBall x₀ ρ, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ N := by
  let S := closedBall x₀ ρ
  have hholder (x y : S) : ‖f x - f y‖ ≤ N * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  obtain ⟨g, hg, hgn⟩ := OAI.Analysis.PDE.Elliptic.exists_convex_holder_extension_of_bounds
    (show S.Nonempty from ⟨x₀, mem_closedBall_self hρ⟩)
    (isClosed_closedBall.isComplete) (convex_closedBall x₀ ρ) hα.le hN
    (fun x : S => f x) (OAI.Analysis.PDE.Nonlinear.continuous_of_holder_bound hα hholder)
    (fun x => hn x x.property) hholder
  exact ⟨g, fun x hx => hg ⟨x, hx⟩, hgn⟩

/-- Extend the actual real coefficient and then take its matrix in the
Hessian-contraction convention, without increasing the Hölder bound. -/
theorem exists_closedBall_matrix_field {m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) {ρ α N : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : 0 ≤ N)
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hn : ∀ x ∈ closedBall x₀ ρ, ‖A x‖ ≤ N)
    (hh : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖A x - A y‖ ≤ N * ‖x-y‖^α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      (∀ x ∈ closedBall x₀ ρ, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A x)) ∧ ‖g‖ ≤ N := by
  obtain ⟨B, hB, hBn⟩ := exists_closedBall_holder_field x₀ hρ hα hN A hn hh
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM B, ?_,
    (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientHolder_le B).trans hBn⟩
  intro x hx
  change OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) = _
  rw [hB x hx]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniformInteriorJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorJetFirstSpace
theorem jet_bounds_on_ball_of_hessian_holder
    (v : E → ℝ) (hv : ContDiff ℝ 2 v) {α N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N)
    (h0 : ∀ x ∈ closedBall (0:E) 2, ‖v x‖ ≤ N)
    (h1 : ∀ x ∈ closedBall (0:E) 2, ‖fderiv ℝ v x‖ ≤ N)
    (h2 : ∀ x ∈ closedBall (0:E) 2, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ N)
    (hH : ∀ x ∈ closedBall (0:E) 2, ∀ y ∈ closedBall (0:E) 2,
      ‖fderiv ℝ (fderiv ℝ v) x-fderiv ℝ (fderiv ℝ v) y‖ ≤ N*‖x-y‖^α) :
    C2JetHolderBoundsOn v (closedBall 0 2) α (6*N) := by
  have hscale x (hx : x ∈ closedBall (0:E) 2) y (hy : y ∈ closedBall (0:E) 2) :
      ‖x-y‖ ≤ 5*‖x-y‖^α := by
    have hx' : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hd4 : ‖x-y‖ ≤ 4 := (norm_sub_le x y).trans (by linarith)
    simpa only [show (1:ℝ)+4=5 by norm_num] using
      le_bounded_rpow (norm_nonneg _) (by norm_num : (0:ℝ)≤4) hd4 hα hα1
  have hN6 : N ≤ 6*N := by linarith
  refine ⟨fun x hx ↦ (h0 x hx).trans hN6,fun x hx ↦ (h1 x hx).trans hN6,
    fun x hx ↦ (h2 x hx).trans hN6,?_,?_,?_⟩
  · intro x hx y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) h1 (convex_closedBall 0 2) hy hx
    have hs := mul_le_mul_of_nonneg_left (hscale x hx y hy) hN
    have hp := Real.rpow_nonneg (norm_nonneg (x-y)) α
    nlinarith
  · intro x hx y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      h2 (convex_closedBall 0 2) hy hx
    have hs := mul_le_mul_of_nonneg_left (hscale x hx y hy) hN
    have hp := Real.rpow_nonneg (norm_nonneg (x-y)) α
    nlinarith
  · intro x hx y hy
    exact (hH x hx y hy).trans (mul_le_mul_of_nonneg_right hN6
      (Real.rpow_nonneg (norm_nonneg _) _))

/-- Exact closed-domain jets control normalized affine jets uniformly
in the center and linear map. The image assumption is purely local. -/
theorem stored_jet_affine_uniform
    {Ω Kset : Set E} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hU0 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hU1 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU2 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (A : E →L[ℝ] E) (b : E) (hA : ‖A‖ ≤ P)
    (himage : MapsTo (fun z ↦ b+A z) (closedBall 0 2) Kset) :
    C2JetHolderBoundsOn (fun z ↦ u (b+A z)) (closedBall 0 2) α
      (6*(affineJetConstant P α*‖U‖)) := by
  obtain ⟨hQ,hq0,hq1,hq2,_,_,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hN := norm_nonneg U
  have h0 x (hx : x ∈ closedBall (0:E) 2) : ‖u (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU0 ⟨b+A x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have h1 x (hx : x ∈ closedBall (0:E) 2) : ‖fderiv ℝ u (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU1 ⟨b+A x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have h2 x (hx : x ∈ closedBall (0:E) 2) : ‖fderiv ℝ (fderiv ℝ u) (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU2 ⟨b+A x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  have hH x (hx : x ∈ closedBall (0:E) 2) y (hy : y ∈ closedBall (0:E) 2) :
      ‖fderiv ℝ (fderiv ℝ u) (b+A x)-fderiv ℝ (fderiv ℝ u) (b+A y)‖ ≤
        ‖U‖*‖(b+A x)-(b+A y)‖^α := by
    rw [← hU2 ⟨b+A x,himage hx⟩,← hU2 ⟨b+A y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨b+A x,himage hx⟩ ⟨b+A y,himage hy⟩
  apply jet_bounds_on_ball_of_hessian_holder (fun z ↦ u (b+A z))
    (hu.comp (contDiff_const.add A.contDiff))
    hα hα1 (mul_nonneg hQ.le hN)
  · intro x hx
    apply (h0 x hx).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq0 hN
  · intro x hx
    rw [localization_affine_first u hu A]
    calc
      _ ≤ ‖fderiv ℝ u (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖*P := mul_le_mul (h1 x hx) hA (norm_nonneg _) hN
      _ = P*‖U‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) (b+A x)‖*‖A‖^2 := localization_affine_second_norm u hu A b x
      _ ≤ ‖U‖*P^2 := mul_le_mul (h2 x hx) hA2 (sq_nonneg _) hN
      _ = P^2*‖U‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) (b+A x)-fderiv ℝ (fderiv ℝ u) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm u hu A b x y
      _ ≤ (‖U‖*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul (hH x hx y hy) hA2
        (sq_nonneg _) (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (‖U‖*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (localization_affine_rpow A b x y hP hA hα) hN) (sq_nonneg _)
      _ = (P^α*P^2*‖U‖)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniformInterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem normalized_affine_mapsTo_ball (L : E →L[ℝ] E) (x₀ : E)
    {r P ρ : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) (hL : ‖L‖ ≤ P)
    (hscale : 2*r*P < ρ) :
    MapsTo (fun z ↦ x₀+L (r • z)) (closedBall 0 2) (ball x₀ ρ) := by
  intro z hz
  have hz' : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  calc
    _ ≤ ‖L‖*‖r • z‖ := L.le_opNorm _
    _ = ‖L‖*(r*‖z‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    _ ≤ P*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hz' hr)
      (mul_nonneg hr (norm_nonneg _)) hP
    _ = 2*r*P := by ring
    _ < ρ := hscale

attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorCutoffFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorCutoffFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorCutoffSecondGroup
theorem exists_radial_cutoff_jet_bound
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v (closedBall 0 2) α N →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x y,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let η : E → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1/2)
  have hη : ContDiff ℝ 3 η := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hs : tsupport η ⊆ closedBall (0:E) 1 := by
    have hh : tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (1/2) : E → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      OAI.Analysis.PDE.Schauder.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη (isCompact_closedBall 0 2) hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0:E) 1) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0:E) 2
    · exact hFn x hx
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F univ 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) (fun x _ ↦ hFnT x)
    (fun x hx y hy ↦ hFh x hx.2 y hy.2)
  constructor
  · intro x
    exact (hFnT x).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x y
    have hh := hFhT x (mem_univ _) y (mem_univ _)
    norm_num only [show (2:ℝ)-1=1 by norm_num,Real.one_rpow,div_one] at hh
    exact hh.trans_eq (by ring)

/-- A single cutoff constant works at every center and for every affine
linear part with the given norm bound. Only its radius-two image is used. -/
theorem exists_uniform_affine_cutoff_hessian_bound
    {Ω Kset : Set E} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : E →L[ℝ] E) (b : E), ‖A‖ ≤ P →
      MapsTo (fun z ↦ b+A z) (closedBall 0 2) Kset →
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) x‖ ≤ C*‖U‖) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨D,hD,hcut⟩ := exists_radial_cutoff_jet_bound (m := m) hα hα1
  have hQ : 0 < affineJetConstant P α := (affineJetConstant_bounds hP).1
  refine ⟨D*(6*affineJetConstant P α),by positivity,?_⟩
  intro A b hA himage u hu U hU0 hU1 hU2
  have hjet := stored_jet_affine_uniform hα hα1 hP u hu U hU0 hU1 hU2 A b hA himage
  have hh := hcut (fun z ↦ u (b+A z)) (hu.comp (contDiff_const.add A.contDiff))
    (6*(affineJetConstant P α*‖U‖)) (by positivity) hjet
  simpa only [mul_assoc] using hh

/-- In particular, the same bound is uniform in all scales `0 < r ≤ 1`
and all centers, when the linear map has a fixed norm bound. -/
theorem exists_uniform_interior_normalized_cutoff_hessian_bound
    {Ω Kset : Set E} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : E →L[ℝ] E) (x₀ : E) (r : ℝ),
      ‖L‖ ≤ P → 0 < r → r ≤ 1 →
      MapsTo (fun z ↦ x₀+L (r • z)) (closedBall 0 2) Kset →
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) x‖ ≤ C*‖U‖) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_affine_cutoff_hessian_bound
    (hΩK := hΩK) hα hα1 hP
  refine ⟨C,hC,?_⟩
  intro L x₀ r hL hr hr1 himage
  have hn : ‖r • L‖ ≤ P := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hL hr.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hP)
  have hm : MapsTo (fun z ↦ x₀+(r • L) z) (closedBall 0 2) Kset := by
    simpa only [smul_apply,map_smul] using himage
  simpa only [smul_apply,map_smul] using hbound (r • L) x₀ hn hm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative full-space lower-jet interpolation, with arbitrary absorption. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

theorem fullspace_gradient_bound {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, |u x| ≤ M) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2*M) := by
  intro x
  let v := fun z => u (x+z)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add contDiff_id)
  have hsecond (z) : fderiv ℝ (fderiv ℝ v) z = fderiv ℝ (fderiv ℝ u) (x+z) := by
    ext a b
    exact second_fderiv_comp_affine u hu (ContinuousLinearMap.id ℝ _) x z a b
  have hfirst : fderiv ℝ v 0 = fderiv ℝ u x := by
    have ht := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num)) x 0
      (ContinuousLinearMap.id ℝ _)
    simpa only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.comp_id] using ht
  have hb := halfspace_gradient_bound k hv hD hM
    (fun z _ => by rw [hsecond]; exact hH (x+z)) (fun z _ => hbound (x+z)) 0 (by simp)
  rwa [hfirst] at hb

theorem fullspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+B*M) ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ ε*H+B*M) ∧
      (∀ x y, |u x-u y| ≤ (ε*H+B*M)*‖x-y‖^α) ∧
      (∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε*H+B*M)*‖x-y‖^α) := by
  let c : ℝ := 1+2*m
  have hc : 0 < c := by dsimp only [c] <;> positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := hessian_interpolation (m := m) hα (div_pos hε hc)
  let B : ℝ := c*B₀+4*m+3
  have hB : 0 < B := by dsimp only [B] <;> positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε/c)*H+B₀*M
  let G : ℝ := m*(D+2*M)
  have hD : 0 ≤ D := by dsimp only [D] <;> positivity
  have hG : 0 ≤ G := by dsimp only [G] <;> positivity
  have hHess : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D := hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, ‖fderiv ℝ u x‖ ≤ G := fullspace_gradient_bound k u hu hD hM hHess hbound
  have hcore : c*D = ε*H+c*B₀*M := by dsimp only [D]; field_simp
  have hc1 : 1 ≤ c := by dsimp only [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmc : (m : ℝ) ≤ c := by dsimp only [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  have hDle : D ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hc1 hD
    dsimp only [B]
    nlinarith
  have hGle : G ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hmc hD
    dsimp only [G, B]
    nlinarith
  have hFU : G+2*M ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hmc hD
    dsimp only [G, B]
    nlinarith
  have hDG : D+2*G ≤ ε*H+B*M := by
    have he : D+2*G = c*D+4*m*M := by dsimp only [G, c] <;> ring
    rw [he, hcore]
    dsimp only [B]
    nlinarith
  have hLipU (x y) : ‖u x-u y‖ ≤ G*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable (by norm_num) z) (fun z _ => hGrad z) (mem_univ y) (mem_univ x)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hLipD (x y) : ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ D*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hDu.differentiable one_ne_zero z) (fun z _ => hHess z) (mem_univ y) (mem_univ x)
  have hHolderU := holder_of_bounded_lipschitz u hα.le hα1 hM hG
    (fun z => by simpa only [Real.norm_eq_abs] using hbound z) hLipU
  have hHolderD := holder_of_bounded_lipschitz (fderiv ℝ u) hα.le hα1 hG hD hGrad hLipD
  refine ⟨fun x => (hHess x).trans hDle, fun x => (hGrad x).trans hGle, ?_, ?_⟩
  · intro x y
    simpa only [Real.norm_eq_abs] using (hHolderU x y).trans
      (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x y
    exact (hHolderD x y).trans (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_LocalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem affine_fullspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)),
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)),
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C] <;> positivity
  obtain ⟨B, hB, hb⟩ := fullspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn x₀ u hu H M hH hM hbound hh x hx
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z
  have h2 := hess z
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hCJ : J ≤ C := by dsimp only [C] <;> nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C] <;> linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_Perturbation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The compact full-space perturbation estimate requires no sign or
symmetry assumption on the small coefficient error. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem fullspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H*(2*R+1)^α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R+1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R+1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R+1)]
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x-z‖ ≤ 2*R+1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x z
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx), norm_zero]
    positivity

theorem fullspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, ‖B x‖ ≤ θ)
    (hB : ∀ x y, ‖B x-B y‖ ≤ M*‖x-y‖^α)
    (hLu : ∀ x y,
      |nondivergenceOperator (fun z => 1-B z) u x - nondivergenceOperator (fun z => 1-B z) u y| ≤ F*‖x-y‖^α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x y, |laplacian u x-laplacian u y| ≤ K*‖x-y‖^α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ C*K*‖x-y‖^α)
    (hsmall : C*(m:ℝ)*m*(θ+M*(2*R+1)^α) ≤ 1/2) :
    ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ 2*C*F*‖x-y‖^α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) univ α (C*F) H₀
    (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))), ∀ y ∈ univ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α) →
      ∀ x ∈ univ, ∀ y ∈ univ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ (C*F+H/2)*‖x-y‖^α := by
    intro H hH hh
    have hsup := fullspace_hessian_bound_of_support k u hR hα hH hs (fun x y => hh x trivial y trivial)
    have hforce := laplacian_perturbation_holder_on B u univ hθ hM hH
      (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      (fun x _ => hclose x) (fun x _ y _ => hB x y) (fun x _ => hsup x) hh (fun x _ y _ => hLu x y)
    have hest := hPoisson (F+(m:ℝ)*m*(θ*H+M*(H*(2*R+1)^α))) (by positivity)
      (fun x y => hforce x trivial y trivial)
    intro x _ y _
    apply (hest x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x y
  simpa only [mul_assoc] using hfinal hstep x trivial y trivial

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A full-space localized estimate matching the boundary perturbation API. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem fullspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P*(m:ℝ)*m*‖B‖*(1+(2*R+1)^α) ≤ 1/2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, χ x ≠ 0 → nondivergenceOperator (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ)-B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z*u z)) x - fderiv ℝ (fderiv ℝ (fun z => χ z*u z)) y‖ ≤
          2*P*‖G‖*‖x-y‖^α := by
  obtain ⟨P, hP, hPoisson⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu F U V hU hV heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ)-B
  let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by funext y; rfl
  have hactual (x) : nondivergenceOperator (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z*u z) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα.le hα1.le A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x) (hV x) (fun hn => by rw [hAval]; exact heq x hn)
  have hs : tsupport (fun z => χ z*u z) ⊆ closedBall 0 R := tsupport_mul_subset_left.trans hχR
  apply fullspace_small_coefficients k (fun z => χ z*u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα.le hα1.le hP.le (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B
  · intro x y
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x y
    rw [hactual, hactual]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · intro K hK hLap x y
    exact hPoisson _ ((hχ.mul hu).of_le (by norm_num)) hχc.mul_right K hK hLap y x
  · nlinarith only [hsmall]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_JetHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual global Hölder lower jets with arbitrarily small top-order cost. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem fullspace_lower_jet_holder {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε*H+B*M ∧ ‖V‖ ≤ ε*H+B*M := by
  obtain ⟨B, hB, hb⟩ := fullspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B+1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hg, hhu, hhv⟩ := hb u hu huc H M hH hM hbound hh
  let U := compactC1Holder u (hu.of_le (by norm_num)) huc hα.le hα1
  let V := compactC1Holder (fderiv ℝ u) (hu.fderiv_right (by norm_num)) (huc.fderiv ℝ) hα.le hα1
  refine ⟨U, V, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
    · intro x
      change ‖u x‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (hbound x).trans (by nlinarith)
    · intro x y
      change ‖u x-u y‖ ≤ _
      rw [Real.norm_eq_abs, dist_eq_norm]
      exact (hhu x y).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
    · intro x
      change ‖fderiv ℝ u x‖ ≤ _
      exact (hg x).trans (by nlinarith)
    · intro x y
      change ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ _
      rw [dist_eq_norm]
      exact (hhv x y).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_CutoffInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.interiorCutoffInterpFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.interiorCutoffInterpFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.interiorCutoffInterpMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.interiorCutoffInterpMatrixSpace
/-- The lower-order cutoff errors are infinitesimal relative to the top
Hölder seminorm. The constant is uniform over a bounded set of coefficients,
and the lower-jet extensions are constructed from the actual solution. -/
theorem fullspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : E → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  obtain ⟨B, hB, hext⟩ := fullspace_lower_jet_holder k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D] <;> positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_Localized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.interiorLocalCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.interiorLocalCutoffMatrixSpace
/-- A local interior estimate with an arbitrarily small top-order error.
No extensions of the solution jets or auxiliary forcing bounds are assumed. -/
theorem fullspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := fullspace_cutoff_schauder hm k hα hα1 hR.le
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := fullspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu F U V hU hV heq
  intro x y
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp

  rw [hscale] at hmul
  exact (hloc x y).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_Nested
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.interiorNestedCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.interiorNestedCutoffMatrixSpace
/-- Nested localization: the equation is needed
only where the cutoffs live, and the top-order error uses the larger
cutoff. No bound on the solution outside that larger support is needed. -/
theorem fullspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : E → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, |η x| ≤ 1) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := fullspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu F H M hH hM hbound hh heq
  have hwbound : ∀ x, |η x * u x| ≤ M := by
    intro x
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x) (hbound x (subset_closure hn))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_Unnormalize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative return from a linear coordinate change.
The constant stays linear in the supplied Hölder bound. -/

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem fullspace_hessian_holder_of_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m))
    {s α H N : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)),
      ∀ y ∈ ball x₀ (s / (N + 1)),
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) _ (hinv y hy))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_LocalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniform local interior estimate for a bounded elliptic Hölder
family. The arbitrarily small top-order error is measured on a fixed larger
normalized cutoff; all remaining terms use only the forcing and the value. -/

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem uniform_interior_local_jet_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧
      r < ρ / (2 * Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
        (∀ x, ∀ y,
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ,
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ,
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds (by
      simpa only [mem_ball, dist_zero_right] using (show ‖x‖ < (1/2 : ℝ) by linarith))
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  obtain ⟨P, hP, hlocal⟩ := fullspace_nested_cutoff_schauder hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  let ρ' := min 1 (ρ / (2 * Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear₂ : r < ρ / (2 * Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrnear₂.trans_le
    (div_le_div_of_nonneg_left hρ.le (by positivity) (by nlinarith [Real.sqrt_nonneg Λ]))
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q] <;> positivity
  refine ⟨r, hr, hrone, hrnear, hrnear₂, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR (‖I‖ + 1) ε' (by positivity) hε'
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_fullspace_local_lower_jets k hα hα1.le hJ hε
  let D := (K + 1) * D₀ * (Q + 1) + D₁
  have hD : 0 < D := by dsimp only [D] <;> positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, d.norm_L, d.norm_inv, ?_⟩
  intro u hu F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  have hb := hestimate d.B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using d.small_B)
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) η hη hηc hηone
    (fun x => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    v hv
    F' H M hH hM (by
      intro x hx
      have hxR : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hηR hx
      exact hbound _ (hnear x hxR)) hh (by
      intro x hn
      have hxR : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval,
        heq _ (hnear x hxR)])
  have hsmall : ∀ x ∈ ball 0 (1/8), ∀ y ∈ ball 0 (1/8),
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    intro x hx y hy
    have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
    have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
    have hbxy := hb x y
    rw [hessian_radialCutoff_mul_eq v (by norm_num) x hxnorm,
      hessian_radialCutoff_mul_eq v (by norm_num) y hynorm] at hbxy
    simpa only [v, hT] using hbxy
  have hback := fullspace_hessian_holder_of_affine u (hu.of_le (by norm_num)) T x₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv hsmall
  have houterbound : ∀ z, |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z
    by_cases hz : z ∈ tsupport η
    · have hzR : ‖z‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hηR hz
      have hvb := hbound _ (hnear z hzR)
      rw [hT, abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 := by
        exact image_eq_zero_of_notMem_tsupport hz
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTinv x₀ u (hu.of_le (by norm_num)) H M hH hM houterbound
    (by simpa only [hT] using hh)
  constructor
  · intro x hx
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) := by
      apply (ball_subset_ball ?_) hx
      dsimp only [δ]
      gcongr
      norm_num
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx'
    have hmore : D₁ * M ≤ D * (‖F‖ + M) := by
      have hDlower : D₁ ≤ D := by
        have hbase : 0 ≤ (K + 1) * D₀ * (Q + 1) := by positivity
        dsimp only [D]
        linarith
      exact (mul_le_mul_of_nonneg_right hDlower hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  intro x hx y hy
  apply (hback x hx y hy).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  apply (schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn).trans
  dsimp only [D]
  nlinarith [norm_nonneg F]


end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_InteriorPointwise
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorPointwiseFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorPointwiseFirstSpace
/-- The physical interior estimate for an actual elliptic-trace equation.
All coefficient and forcing bounds are restricted to K. The radius is
fixed before the small error, and the constant before the solution. -/
theorem interior_pointwise_schauder (hm : 3 ≤ m)
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α ell Λ N ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ)
    (x₀ : E) (hball : closedBall x₀ ρ ⊆ K) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : E → E →L[ℝ] E,
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N*‖x-y‖^α) →
      (∀ z, ell*‖z‖^2 ≤ inner ℝ z (A x₀ z)) →
      (∀ z, inner ℝ z (A x₀ z) ≤ Λ*‖z‖^2) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → ∀ F : E → ℝ,
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ B M, 0 ≤ B → 0 ≤ M →
      (∀ x ∈ K, ‖u x‖ ≤ M) →
      (∀ x ∈ K, ‖F x‖ ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, ‖F x-F y‖ ≤ B*‖x-y‖^α) →
      (∀ x ∈ K, OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      (∀ x ∈ closedBall x₀ δ,
        ‖u x‖ ≤ ε*‖U‖+D*(B+M) ∧
        ‖fderiv ℝ u x‖ ≤ ε*‖U‖+D*(B+M) ∧
        ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*‖U‖+D*(B+M)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε*‖U‖+D*(B+M))*‖x-y‖^α) := by
  let k : Fin m := ⟨0, by omega⟩
  obtain ⟨C, hC, hcut⟩ := exists_uniform_interior_normalized_cutoff_hessian_bound
    (hΩK := hΩK) hα.le hα1.le (Real.sqrt_nonneg Λ)
  obtain ⟨r, hr, hrone, hrnear, hrnear₂, δ, hδ, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_interior_local_jet_schauder hm k hα hα1 hell hΛ hN hρ
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro ε hε
  let ε' := ε/(C+1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε' hε'
  let D := D₀+1
  have hD : 0 < D := by dsimp only [D] <;> positivity
  refine ⟨D, hD, ?_⟩
  intro A hAs hAn hAh hlower hupper u hu F U hU₀ hU₁ hU₂ B M hB hM hub hFn hFh heq
  have h₀K : x₀ ∈ K := hball (mem_closedBall_self hρ.le)
  obtain ⟨A', hA', hA'n⟩ := exists_closedBall_matrix_field x₀ hρ.le hα hN A
    (fun x hx => hAn x (hball hx))
    (fun x hx y hy => hAh x (hball hx) y (hball hy))
  have hpd : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' x₀).PosDef := by
    rw [hA' x₀ (mem_closedBall_self hρ.le)]
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ (hAs _ h₀K)
    intro z hz
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hell (sq_pos_of_pos (norm_pos_iff.mpr hz))) (hlower z)
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' x₀) = A x₀ := by
    rw [hA' x₀ (mem_closedBall_self hρ.le)]
    exact OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ (hAs _ h₀K)
  obtain ⟨L, hL, hLi, hLestimate⟩ := hestimate A' hA'n x₀ hpd
    (by simpa only [hclm] using hlower) (by simpa only [hclm] using hupper)
  obtain ⟨F', hF', hF'n⟩ := exists_closedBall_holder_field x₀ hρ.le hα hB F
    (fun x hx => hFn x (hball hx))
    (fun x hx y hy => hFh x (hball hx) y (hball hy))
  have hscale : 2*r*Real.sqrt Λ < ρ := by
    have hh := (lt_div_iff₀ (by positivity)).mp hrnear₂
    nlinarith
  have himage : MapsTo (fun z => x₀+L (r • z)) (closedBall 0 2) K :=
    (normalized_affine_mapsTo_ball L.toContinuousLinearMap x₀ hr.le
      (Real.sqrt_nonneg Λ) hL hscale).mono_right (ball_subset_closedBall.trans hball)
  have houter := (hcut L.toContinuousLinearMap x₀ r hL hr hrone himage
    u (hu.of_le (by norm_num)) U hU₀ hU₁ hU₂).2
  have hactual (x : E) (hx : x ∈ ball x₀ ρ) :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    have hxclosed := ball_subset_closedBall hx
    have hxK := hball hxclosed
    rw [hF' x hxclosed]
    have hm : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') u x =
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun y => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A y)) u x := by
      apply OAI.Analysis.PDE.Schauder.nondivergenceOperator_congr_at
      exact hA' x hxclosed
    rw [hm, ← OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator A u (hu.of_le (by norm_num)) x (hAs _ hxK)]
    exact heq x hxK
  obtain ⟨hjets, hholder⟩ := hLestimate u hu F' (C*‖U‖) M (by positivity) hM
    (fun x hx => by simpa only [Real.norm_eq_abs] using hub x (hball (ball_subset_closedBall hx)))
    hactual houter
  have hbudget : ε'*(C*‖U‖)+D₀*(‖F'‖+M) ≤ ε*‖U‖+D*(B+M) := by
    have hs : ε'*C ≤ ε := by
      dsimp only [ε']
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have herr := mul_le_mul_of_nonneg_right hs (norm_nonneg U)
    have hforce : D₀*(‖F'‖+M) ≤ D*(B+M) := by
      have hD₀D : D₀ ≤ D := by dsimp only [D] <;> linarith
      exact mul_le_mul hD₀D (by linarith) (by positivity) hD.le
    nlinarith
  have hvalue : M ≤ ε*‖U‖+D*(B+M) := by
    have hD1 : 1 ≤ D := by dsimp only [D] <;> linarith
    have hb := mul_le_mul_of_nonneg_right hD1 (add_nonneg hB hM)
    nlinarith [mul_nonneg hε.le (norm_nonneg U)]
  have hsmall (x : E) (hx : x ∈ closedBall x₀ (δ/2)) : x ∈ ball x₀ δ :=
    lt_of_le_of_lt hx (half_lt_self hδ)
  constructor
  · intro x hx
    obtain ⟨h₀,h₁,h₂⟩ := hjets x (hsmall x hx)
    exact ⟨(by simpa only [Real.norm_eq_abs] using h₀.trans hvalue), h₁.trans hbudget, h₂.trans hbudget⟩
  · intro x hx y hy
    exact (hholder x (hsmall x hx) y (hsmall y hy)).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_RealOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

theorem detRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (detRealOperator A).toLinearMap.IsSymmetric := OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _

theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (OAI.LinearAlgebra.Moore.mooreDifferential n A
      (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const

theorem detRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator (A y)) f x = mooreLinearization A f x := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (detOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x)]
  change OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
    (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix (fderiv ℝ (gradient f) x))) = _
  rw [operatorCoordinateMatrix_fderiv_gradient hf]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_GlobalSchauderCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The concrete Moore coefficients and the actual C²-jet equation satisfy
the coefficient and equation hypotheses of the global Schauder estimate. -/

open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

theorem inner_operator_upper_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) {M : ℝ} (hA : ‖A‖ ≤ M) (v : E) :
    inner ℝ v (A v) ≤ M * ‖v‖ ^ 2 := by
  calc
    inner ℝ v (A v) ≤ |inner ℝ v (A v)| := le_abs_self _
    _ ≤ ‖v‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (M * ‖v‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v)))
      (norm_nonneg v)
    _ = M * ‖v‖ ^ 2 := by ring

theorem continuous_moore_schauder_coefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun x => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) :=
  (contDiff_detRealOperator n 0).continuous.comp
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ)

theorem ellipticTrace_eq_of_moore_jet_equation {n : ℕ}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU2 : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (F : CoordinateSpace n 4 → ℝ)
    (heq : ∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x) = F x) :
    ∀ x ∈ D, OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => detRealOperator (A y)) u x = F x := by
  intro x hx
  rw [detRealOperator_linearization A hu x]
  have h := heq ⟨x, hx⟩
  rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots U u ⟨x, hx⟩
    (hU2 ⟨x, hx⟩)] at h
  exact h

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_GlobalSchauderGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed linear coordinate changes for the periodic global Schauder estimate. -/

open Set Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
theorem LatticePeriodic.comp_domain_equiv {W : Type*}
    {e : F ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : F → W}
    (hf : LatticePeriodic e b f) (L : E ≃L[ℝ] F) :
    LatticePeriodic (L.trans e) b (f ∘ L) := by
  intro x l
  simpa [Function.comp_def] using hf (L x) l

/-- Nonvanishing of the defining-function differential is invariant under
a genuine linear change of coordinates. -/
theorem regular_level_comp_equiv (L : E ≃L[ℝ] F) {r : F → ℝ}
    (hr : Differentiable ℝ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∀ x, (r ∘ L) x = 0 → fderiv ℝ (r ∘ L) x ≠ 0 := by
  intro x hx hz
  apply hreg (L x) hx
  have hcomp : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap := by
    rw [fderiv_comp x (hr (L x)) L.differentiableAt, L.fderiv]
  rw [hcomp] at hz
  ext v
  have hv := congrArg (fun A : E →L[ℝ] ℝ => A (L.symm v)) hz
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L.apply_symm_apply, zero_apply] using hv

theorem sublevel_transverse_bound_comp_equiv
    (L : E ≃L[ℝ] F) (e : F ≃L[ℝ] P × V)
    {K : Set V} {r : F → ℝ}
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K) :
    ∀ x, (r ∘ L) x ≤ 0 → ((L.trans e) x).2 ∈ K := by
  intro x hx
  exact hbound (L x) hx

omit [Fintype ι] in
/-- The flattened defining function has exactly the same periodic sublevel
geometry; in particular no new regular-boundary hypothesis is introduced. -/
theorem fourSlot_schauder_geometry {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ContDiff ℝ 3 (r ∘ (flattenFourSlots n).symm) ∧
    LatticePeriodic ((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) b
      (r ∘ (flattenFourSlots n).symm) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x ≤ 0 →
      (((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) x).2 ∈ K) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x = 0 →
      fderiv ℝ (r ∘ (flattenFourSlots n).symm) x ≠ 0) := by
  refine ⟨hr.comp (flattenFourSlots n).symm.contDiff,
    hrp.comp_domain_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv,
    sublevel_transverse_bound_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv e hbound, ?_⟩
  exact regular_level_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv
    (hr.differentiable (by norm_num)) hreg

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd

theorem norm_fderiv_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖fderiv ℝ u (e x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [fderiv_isometry_comp e u hu]
  simpa only [e.norm_map] using (fderiv ℝ u (e x)).le_opNorm (e v)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.instNormedSpaceRealContinuousLinearMapId_solutions_2
theorem norm_second_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

theorem norm_second_sub_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)

theorem bilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e A B h)
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm

theorem norm_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖ := by
  apply le_antisymm (norm_fderiv_isometry_comp_le e u hu x)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := (fderiv ℝ (u ∘ e) x).le_opNorm (e.symm v)
  simpa only [fderiv_isometry_comp e u hu, LinearIsometryEquiv.apply_symm_apply,
    e.symm.norm_map] using h

theorem norm_second_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

theorem norm_second_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ =
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.instNormedAddCommGroupContinuousLinearMapRealId_solutions_2
/-- The reverse norm comparison requires only the exact stored jets, not an
extension operator or a boundary regularity premise. -/
theorem C2Holder_norm_le_isometry_pullback
    {Ω K : Set F} (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α)
    (h0 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (h1 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (hv0 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u (e x))
    (hv1 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x)
    (hv2 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) :
    ‖U‖ ≤ ‖V‖ := by
  let lift (x : K) : e ⁻¹' K := ⟨e.symm x, by simpa only [mem_preimage,
    LinearIsometryEquiv.apply_symm_apply] using x.property⟩
  have he (x : K) : e (lift x) = (x : F) := e.apply_symm_apply x
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg V)
  · intro x
    rw [h0, ← he x, ← hv0]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value V).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le V)
  · intro x
    rw [h1, ← he x, ← norm_fderiv_isometry_comp e u (hu.differentiable (by norm_num)), ← hv1]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V).norm_coe_le_norm _).trans
      (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le V)
  · intro x
    rw [h2, ← he x, ← norm_second_isometry_comp e u hu, ← hv2]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le V.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro x y
    rw [h2, h2, ← he x, ← he y, ← norm_second_sub_isometry_comp e u hu, ← hv2, ← hv2]
    have h := OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder V (lift x) (lift y)
    have hd : dist (lift x) (lift y) = dist x y := by
      exact e.symm.isometry.dist_eq x y
    simpa only [hd, Subtype.dist_eq, e.isometry.dist_eq] using h

/-- A genuine C³ representative and all three stored jets transport to the
preimage domain under an isometry, without any loss in the C²,α norm. -/
theorem exists_C2Holder_isometry_pullback
    {Ω K : Set F} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 3 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (h0 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (h1 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    ∃ V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α,
      ContDiff ℝ 3 (u ∘ e) ∧ ‖V‖ = ‖U‖ ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u (e x)) ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x) ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have huv : ContDiff ℝ 3 (u ∘ e) := hu.comp e.contDiff
  have hval (x : E) (hx : x ∈ e ⁻¹' K) : ‖u (e x)‖ ≤ ‖U‖ := by
    rw [← h0 ⟨e x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have hfirst (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖U‖ := by
    apply (norm_fderiv_isometry_comp_le e u (hu2.differentiable (by norm_num)) x).trans
    rw [← h1 ⟨e x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans
      (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have hsecond (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖U‖ := by
    apply (norm_second_isometry_comp_le e u hu2 x).trans
    rw [← h2 ⟨e x, hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le U.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hholder (x : E) (hx : x ∈ e ⁻¹' K) (y : E) (hy : y ∈ e ⁻¹' K) :
      ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
        ‖U‖ * dist x y ^ α := by
    apply (norm_second_sub_isometry_comp_le e u hu2 x y).trans
    rw [← h2 ⟨e x, hx⟩, ← h2 ⟨e y, hy⟩]
    simpa only [Subtype.dist_eq, e.isometry.dist_eq] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨e x, hx⟩ ⟨e y, hy⟩
  let V := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff (hΩ.preimage e.continuous) (preimage_mono hΩK)
    hα (u ∘ e) (huv.of_le (by norm_num)) hval hfirst hsecond hholder
  refine ⟨V, huv, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply le_antisymm ?_ (C2Holder_norm_le_isometry_pullback hΩK hα e u hu2 U V
    h0 h1 h2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg U)
  · intro x
    exact hval x x.property
  · intro x
    exact hfirst x x.property
  · intro x
    exact hsecond x x.property
  · intro x y
    exact hholder x x.property y y.property

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometryEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_isometryConjugate_le (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [isometryConjugate_apply, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)

@[simp] theorem norm_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ = ‖A‖ := by
  apply le_antisymm (norm_isometryConjugate_le e A)
  simpa only [isometryConjugate_symm] using norm_isometryConjugate_le e.symm (isometryConjugate e A)

theorem inner_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (isometryConjugate e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]

theorem isometryConjugate_isSymmetric (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (isometryConjugate e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (isometryConjugate e A v) w = inner ℝ v (isometryConjugate e A w)
  have hr : inner ℝ v (isometryConjugate e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_isometryConjugate, hr]
  exact hA (e v) (e w)

theorem continuous_isometryConjugate_field (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (hA : Continuous A) :
    Continuous (fun x ↦ isometryConjugate e (A (e x))) := by
  exact continuous_const.clm_comp ((hA.comp e.continuous).clm_comp continuous_const)

theorem isometryConjugate_holder (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    {K : Set F} {M α : ℝ}
    (hA : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ M * dist x y ^ α)
    {x y : E} (hx : x ∈ e ⁻¹' K) (hy : y ∈ e ⁻¹' K) :
    ‖isometryConjugate e (A (e x)) - isometryConjugate e (A (e y))‖ ≤
      M * dist x y ^ α := by
  rw [← isometryConjugate_sub, norm_isometryConjugate]
  simpa only [e.isometry.dist_eq] using hA (e x) hx (e y) hy

section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The genuine Hessian operator transforms by the same isometric conjugation. -/
theorem hessianOperator_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      isometryConjugate e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [inner_isometryConjugate]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at (hu.comp e.contDiff).contDiffAt,
    OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at hu.contDiffAt]
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem isometryConjugate_comp (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (isometryConjugate e A).comp (isometryConjugate e B) = isometryConjugate e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem trace_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (isometryConjugate e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _

/-- Exact transport of the actual nondivergence elliptic equation. -/
theorem ellipticTrace_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ isometryConjugate e (A (e y))) (u ∘ e) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (e x) := by
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace
  rw [hessianOperator_isometry_pullback e u hu, isometryConjugate_comp,
    trace_isometryConjugate]

end FiniteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative compact-cover globalization preserving the original
Hölder exponent and the linear dependence on the data norm. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem compact_family_fixed_holder_of_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D] <;> linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D] <;> linarith
  refine ⟨D, by dsimp [D] <;> positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_CompactSchauderAbsorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

/-- The loss in passing from a fixed local cover to a global Hölder bound
depends on the cover, not on the function or its local bound. -/
theorem compact_fixed_cover_holder_constant
    {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : X → E) M, 0 ≤ M →
      (∀ x y, dist y x ≤ r x → ‖f y‖ ≤ M ∧
        ∀ z, dist z x ≤ r x → ‖f y-f z‖ ≤ M * dist y z ^ α) →
      (∀ x, ‖f x‖ ≤ C * M) ∧
      (∀ x y, ‖f x-f y‖ ≤ C * M * dist x y ^ α) := by
  let P := {p : (X → E) × ℝ // 0 ≤ p.2 ∧
    ∀ x y, dist y x ≤ r x → ‖p.1 y‖ ≤ p.2 ∧
      ∀ z, dist z x ≤ r x → ‖p.1 y-p.1 z‖ ≤ p.2 * dist y z ^ α}
  have hloc : ∀ x ∈ (univ : Set X), ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (p : P) y, y ∈ (univ : Set X) → dist y x ≤ ρ →
        ‖p.val.1 y‖ ≤ C * p.val.2 ∧
        ∀ z, z ∈ (univ : Set X) → dist z x ≤ ρ →
          ‖p.val.1 y-p.val.1 z‖ ≤ C * p.val.2 * dist y z ^ α := by
    intro x _
    refine ⟨r x, 1, hr x, zero_lt_one, ?_⟩
    intro p y _ hy
    obtain ⟨hn, hh⟩ := p.property.2 x y hy
    refine ⟨by simpa only [one_mul] using hn, ?_⟩
    intro z _ hz
    simpa only [one_mul] using hh z hz
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local
    (isCompact_univ : IsCompact (univ : Set X))
    (fun p : P => p.val.1) (fun p : P => p.val.2)
    (fun p => p.property.1) hα hloc
  refine ⟨C, hC, ?_⟩
  intro f M hM hlocal
  let p : P := ⟨(f, M), hM, hlocal⟩
  exact ⟨fun x => hn p x (mem_univ x),
    fun x y => hh p x (mem_univ x) y (mem_univ y)⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SchauderAbsorption
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

omit [NormedSpace ℝ F] in
theorem lattice_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : LatticePeriodic e b g) {M : ℝ}
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M) : ∀ x, r x ≤ 0 → ‖g x‖ ≤ M := by
  intro x hx
  let y := latticeRepresentative e b x
  have hy : y ∈ latticeSublevelCell e b K r :=
    latticeRepresentative_mem_sublevelCell e b hr hbounded hx
  have hb : closedBall y 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
    (closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hy))
  have hys : y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} :=
    ⟨hb (by simp), hy.2⟩
  have h := hn y hys
  simpa only [y, hg.representative] using h

/-- A Hölder norm on the infinite periodic domain is controlled by a
single thickened fundamental cell. Both points are translated together. -/
theorem lattice_holder_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (g : E → F) (hg : LatticePeriodic e b g)
    (v : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value v x = g x)
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M)
    (hh : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
        ‖g x-g y‖ ≤ M * dist x y ^ α) :
    ‖v‖ ≤ 3 * M := by
  have hglobal := lattice_norm_le_of_thickened_cell e b hr hbounded g hg hn
  have hholder := lattice_holder_of_thickened_cell e b hr hbounded
    (fun _ : Unit => g) (fun _ => hg) hα hM hM
    (fun _ => hglobal) (fun _ => hh)
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity) v
  · intro x
    rw [hv]
    exact (hglobal x x.property).trans (by linarith)
  · intro x y
    rw [hv, hv]
    change ‖g (x : E)-g (y : E)‖ ≤ 3 * M * dist (x : E) (y : E) ^ α
    have h := hholder () x x.property y y.property
    convert h using 1 <;> first | rfl | ring

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_JetAbsorption
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicAbsorbFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicAbsorbFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicAbsorbSecondGroup
/-- Global C²,α absorption for actual periodic jets from a fixed local
cover of the thickened fundamental cell. Only the top derivative requires
local Hölder differences; the lower jets require local supremum bounds. -/
theorem lattice_C2Holder_norm_absorption
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (ρ : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}) → ℝ)
    (hρ : ∀ x, 0 < ρ x)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (u : I → E → F) (hup : ∀ i, LatticePeriodic e b (u i))
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (v : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv₀ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x = u i x)
    (hv₁ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x = fderiv ℝ (u i) x)
    (hv₂ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (v i) x = fderiv ℝ (fderiv ℝ (u i)) x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i
      (x y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ x →
        ‖u i y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (u i) y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ x →
          ‖fderiv ℝ (fderiv ℝ (u i)) y - fderiv ℝ (fderiv ℝ (u i)) z‖ ≤
            (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA, hcover⟩ := OAI.Analysis.PDE.Schauder.compact_fixed_cover_holder_constant
    (E := E →L[ℝ] E →L[ℝ] F) ρ hρ hα
  let J := 3*A+1
  have hJ : 0 < J := by dsimp [J] <;> positivity
  obtain ⟨D, hD, hloc⟩ := hlocal (1/(2*J)) (by positivity)
  refine ⟨2*J*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  let M := (1/(2*J))*‖v i‖+D*N i
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hpoint (x : S) := hloc i x x (by simpa using (hρ x).le)
  have hzero := lattice_norm_le_of_thickened_cell e b hrp hbounded (u i) (hup i)
    (fun x hx => (hpoint ⟨x, hx⟩).1)
  have hfirst := lattice_norm_le_of_thickened_cell e b hrp hbounded
    (fderiv ℝ (u i)) (hup i).fderiv (fun x hx => (hpoint ⟨x, hx⟩).2.1)
  obtain ⟨hn, hh⟩ := hcover (fun x : S => fderiv ℝ (fderiv ℝ (u i)) x) M hM
    (fun x y hy => (hloc i x y hy).2.2)
  have htop : ‖(v i).val.2.2‖ ≤ 3*(A*M) :=
    lattice_holder_norm_le_of_thickened_cell e b hrp hbounded hα.le
      (mul_nonneg hA.le hM) (fderiv ℝ (fderiv ℝ (u i))) (hup i).fderiv.fderiv
      (v i).val.2.2 (hv₂ i) (fun x hx => hn ⟨x, hx⟩)
      (fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩)
  have hzeroN : ‖(v i).val.1‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr (by
    intro x
    change ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x‖ ≤ M
    rw [hv₀]
    exact hzero x x.property)
  have hfirstN : ‖(v i).val.2.1‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr (by
    intro x
    change ‖OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x‖ ≤ M
    rw [hv₁]
    exact hfirst x x.property)
  have hMJ : M ≤ J*M := by dsimp [J] <;> nlinarith
  have hAM : 3*(A*M) ≤ J*M := by dsimp [J] <;> nlinarith
  have hnorm : ‖v i‖ ≤ J*M :=
    max_le (hzeroN.trans hMJ) (max_le (hfirstN.trans hMJ) (htop.trans hAM))
  have hid : J*M = ‖v i‖/2+J*D*N i := by dsimp [M]; field_simp
  rw [hid] at hnorm
  nlinarith only [hnorm]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PointwiseSchauderCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder

/-- A finite refinement of arbitrary positive pointwise ball radii. The
refined radius at each point is fixed before any analytic constants are chosen. -/
theorem compact_refined_ball_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ s : X → ℝ, (∀ x, 0 < s x) ∧ ∃ t : Finset X,
      ∀ x, ∃ c ∈ t, ∀ y, dist y x ≤ s x → dist y c ≤ r c := by
  classical
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun x => ball x (r x / 2)) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hr x))⟩)
  have hcover : ∀ x : X, ∃ c, c ∈ t ∧ dist x c < r c / 2 := by
    intro x
    obtain ⟨c, hc⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hct, hxc⟩ := mem_iUnion.mp hc
    exact ⟨c, hct, mem_ball.mp hxc⟩
  choose c hc hxc using hcover
  refine ⟨fun x => r (c x) / 2, fun x => half_pos (hr (c x)), t, ?_⟩
  intro x
  refine ⟨c x, hc x, ?_⟩
  intro y hy
  exact (dist_triangle y x (c x)).trans (by linarith [hxc x])

/-- Pointwise-center constants become one uniform constant after passing to
a fixed finite refinement. The local radius is chosen before the small error. -/
theorem compact_pointwise_jet_constants
    {X F₀ F₁ F₂ I : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : I → X → F₀) (f₁ : I → X → F₁) (f₂ : I → X → F₂)
    (α : ℝ) (H N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : X, ∃ r > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x r (ε * H i + D * N i)) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ ∀ ε > 0, ∃ D > 0, ∀ i x,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x (r x) (ε * H i + D * N i) := by
  classical
  choose r hr hloc using hlocal
  obtain ⟨s, hs, t, ht⟩ := compact_refined_ball_cover r hr
  refine ⟨s, hs, ?_⟩
  intro ε hε
  choose D hD hbound using (fun x => hloc x ε hε)
  let B := 1 + ∑ x ∈ t, D x
  have hsum : 0 ≤ ∑ x ∈ t, D x := Finset.sum_nonneg (fun x _ => (hD x).le)
  have hB : 0 < B := by dsimp only [B] <;> linarith
  refine ⟨B, hB, ?_⟩
  intro i x
  obtain ⟨c, hct, hc⟩ := ht x
  have hcB : D c ≤ B := by
    have hd := Finset.single_le_sum (fun z (_ : z ∈ t) => (hD z).le) hct
    dsimp only [B]
    linarith
  have hbudget : ε * H i + D c * N i ≤ ε * H i + B * N i :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hcB (hN i))
  intro y hy
  obtain ⟨h₀, h₁, h₂, hh⟩ := hbound c i y (hc y hy)
  refine ⟨h₀.trans hbudget, h₁.trans hbudget, h₂.trans hbudget, ?_⟩
  intro z hz
  exact (hh z (hc z hz)).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PointwiseSchauderAbsorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.pointwiseAbsorbFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pointwiseAbsorbFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pointwiseAbsorbSecondGroup
/-- Periodic C²,α absorption when each point has its own neighborhood and
its own small-error constant. No uniform dependence on the chosen charts
is required: a finite refinement is chosen before the absorption parameter. -/
theorem lattice_C2Holder_norm_absorption_of_pointwise
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (u : I → E → F) (hup : ∀ i, LatticePeriodic e b (u i))
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (v : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv₀ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x = u i x)
    (hv₁ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x = fderiv ℝ (u i) x)
    (hv₂ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (v i) x = fderiv ℝ (fderiv ℝ (u i)) x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
      ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i
      (y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ →
        ‖u i y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (u i) y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ →
          ‖fderiv ℝ (fderiv ℝ (u i)) y - fderiv ℝ (fderiv ℝ (u i)) z‖ ≤
            (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨ρ, hρ, huniform⟩ := OAI.Analysis.PDE.Schauder.compact_pointwise_jet_constants
    (fun i (x : S) => u i x)
    (fun i (x : S) => fderiv ℝ (u i) x)
    (fun i (x : S) => fderiv ℝ (fderiv ℝ (u i)) x)
    α (fun i => ‖v i‖) N hN hlocal
  apply lattice_C2Holder_norm_absorption e b hK hr hrp hbounded ρ hρ hα
    u hup v hv₀ hv₁ hv₂ N hN
  intro ε hε
  obtain ⟨D, hD, hb⟩ := huniform ε hε
  exact ⟨D, hD, fun i x y hy => hb i x y hy⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SchauderFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {P V ι I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Uniform global periodic Schauder estimate for an arbitrary family of
actual equations. Local chart constants need not be uniform: their radii
precede the small error and compactness selects finitely many charts. -/
theorem periodic_schauder_family (hm : 3 ≤ m)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : E → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (A : I → E → E →L[ℝ] E) (hA : ∀ i, Continuous (A i))
    (hAs : ∀ i x, r x ≤ 0 → (A i x).toLinearMap.IsSymmetric)
    (hAl : ∀ i x, r x ≤ 0 → ∀ z, ell*‖z‖^2 ≤ inner ℝ z (A i x z))
    (hAu : ∀ i x, r x ≤ 0 → ∀ z, inner ℝ z (A i x z) ≤ Λ*‖z‖^2)
    (hAn : ∀ i x, r x ≤ 0 → ‖A i x‖ ≤ N)
    (hAh : ∀ i x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖A i x-A i y‖ ≤ N*dist x y^α)
    (u : I → E → ℝ) (hu : ∀ i, ContDiff ℝ 3 (u i))
    (hup : ∀ i, LatticePeriodic e b (u i))
    (hu0 : ∀ i x, r x = 0 → u i x = 0)
    (F : I → E → ℝ) (B M : I → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hFn : ∀ i x, r x ≤ 0 → |F i x| ≤ B i)
    (hFh : ∀ i x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      |F i x-F i y| ≤ B i*dist x y^α)
    (hun : ∀ i x, r x ≤ 0 → |u i x| ≤ M i)
    (heq : ∀ i x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace (A i) (u i) x = F i x)
    (U : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU0 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (U i) x = u i x)
    (hU1 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U i) x = fderiv ℝ (u i) x)
    (hU2 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U i) x = fderiv ℝ (fderiv ℝ (u i)) x) :
    ∃ C > 0, ∀ i, ‖U i‖ ≤ C*(B i+M i) := by
  apply lattice_C2Holder_norm_absorption_of_pointwise e b hK hr.continuous hrp hbounded hα
    u hup U hU0 hU1 hU2 (fun i => B i+M i) (fun i => add_nonneg (hB i) (hM i))
  intro x
  have hx : r (x : E) ≤ 0 := x.property.2
  rcases lt_or_eq_of_le hx with hxi | hxb
  · have hopen : IsOpen {z : E | r z < 0} := isOpen_lt hr.continuous continuous_const
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp hopen x hxi
    have hρclosed : closedBall (x : E) (ρ/2) ⊆ {z : E | r z ≤ 0} := by
      intro z hz
      have hzb : z ∈ ball (x : E) ρ := lt_of_le_of_lt hz (half_lt_self hρ)
      have hzneg : r z < 0 := hρball hzb
      exact hzneg.le
    obtain ⟨δ, hδ, hlocal⟩ := interior_pointwise_schauder (hΩK := hΩD)
      hm hα hα1 hell hΛ hN (half_pos hρ) x hρclosed
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hestimate⟩ := hlocal ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    obtain ⟨hjets, hholder⟩ := hestimate (A i) (hAs i) (hAn i)
      (by simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hAh i) (hAl i x hx) (hAu i x hx)
      (u i) (hu i) (F i) (U i) (hU0 i) (hU1 i) (hU2 i) (B i) (M i) (hB i) (hM i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hun i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hFn i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, dist_eq_norm] using hFh i) (heq i)
    have hyball : (y : E) ∈ closedBall (x : E) δ := hy
    obtain ⟨h0, h1, h2⟩ := hjets y hyball
    refine ⟨h0, h1, h2, ?_⟩
    intro z hz
    have hzball : (z : E) ∈ closedBall (x : E) δ := hz
    simpa only [Subtype.dist_eq, dist_eq_norm] using hholder y hyball z hzball
  · let k : Fin m := ⟨0, by omega⟩
    obtain ⟨δ, hδ, hlocal⟩ := boundary_pointwise_schauder (hΩD := hΩD)
      hm k r hr x hxb (hreg x hxb) hell hΛ hN hα hα1
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hestimate⟩ := hlocal ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    have hjet := hestimate (A i) (hA i) (hAs i) (hAl i) (hAu i) (hAn i) (hAh i)
      (u i) (hu i) (hu0 i) (F i) (B i) (M i) (hB i) (hM i)
      (hFn i) (hFh i) (hun i) (heq i) (U i) (hU0 i) (hU1 i) (hU2 i)
    have hyball : (y : E) ∈ closedBall (x : E) δ ∩ {z | r z ≤ 0} := ⟨hy, y.property.2⟩
    refine ⟨?_, hjet.first y hyball, hjet.second y hyball, ?_⟩
    · simpa only [Real.norm_eq_abs] using hjet.value y hyball
    intro z hz
    have hzball : (z : E) ∈ closedBall (x : E) δ ∩ {z | r z ≤ 0} := ⟨hz, z.property.2⟩
    simpa only [Subtype.dist_eq, dist_eq_norm] using hjet.second_holder y hyball z hzball

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin m)

omit [Fintype ι] in
theorem PeriodicSchauderData.solution_bound
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α ell Λ N : ℝ}
    (d : PeriodicSchauderData e b r hΩD α ell Λ N)
    (x : E) (hx : r x ≤ 0) : |d.solution x| ≤ ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖ := by
  have hv := (OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets).norm_coe_le_norm ⟨x, hx⟩
  simpa only [d.jets_value, Real.norm_eq_abs] using hv

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Uniform_Schauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- One global Schauder constant for every admissible coefficient field,
right side, and smooth solution on a fixed periodic regular sublevel. -/
theorem uniform_periodic_schauder_data (hm : 3 ≤ m)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : E → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ d : PeriodicSchauderData e b r hΩD α ell Λ N,
      ‖d.jets‖ ≤ C*(d.forcingBound+‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖) := by
  let I := PeriodicSchauderData e b r hΩD α ell Λ N
  exact periodic_schauder_family hm e b hK r hr hrp hbounded hreg
    hα hα1 hell hΛ hN
    (fun d : I => d.coefficient) (fun d => d.coefficient_continuous)
    (fun d => d.coefficient_symmetric) (fun d => d.elliptic_lower)
    (fun d => d.elliptic_upper) (fun d => d.coefficient_norm) (fun d => d.coefficient_holder)
    (fun d => d.solution) (fun d => d.solution_smooth) (fun d => d.solution_periodic)
    (fun d => d.solution_zero) (fun d => d.forcing) (fun d => d.forcingBound)
    (fun d => ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖) (fun d => d.forcingBound_nonneg)
    (fun d => norm_nonneg _) (fun d => d.forcing_norm) (fun d => d.forcing_holder)
    (fun d => d.solution_bound) (fun d => d.equation) (fun d => d.jets)
    (fun d => d.jets_value) (fun d => d.jets_first) (fun d => d.jets_second)

/-- Expanded form of the uniform global estimate. Only the C⁰ norm of
the solution remains on the right; no assumed local estimate, extension,
inverse, or regularity theorem is part of the hypotheses. -/
theorem uniform_periodic_schauder (hm : 3 ≤ m)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : E → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ A : E → E →L[ℝ] E, Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : E, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : E, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N*dist x y^α) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → LatticePeriodic e b u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : E → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B*dist x y^α) →
      (∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ‖U‖ ≤ C*(B+‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖) := by
  obtain ⟨C, hC, hdata⟩ := uniform_periodic_schauder_data hm e b hK r hr hrp hbounded hreg
    (hΩD := hΩD) hα hα1 hell hΛ hN
  refine ⟨C, hC, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hup hu0 F B hB hFn hFh heq U hU0 hU1 hU2
  exact hdata {
    coefficient := A
    coefficient_continuous := hA
    coefficient_symmetric := hAs
    elliptic_lower := hAl
    elliptic_upper := hAu
    coefficient_norm := hAn
    coefficient_holder := hAh
    solution := u
    solution_smooth := hu
    solution_periodic := hup
    solution_zero := hu0
    forcing := F
    forcingBound := B
    forcingBound_nonneg := hB
    forcing_norm := hFn
    forcing_holder := hFh
    equation := heq
    jets := U
    jets_value := hU0
    jets_first := hU1
    jets_second := hU2 }

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_GlobalSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore operators satisfy the uniform periodic Schauder
estimate.  The analytic estimate is proved by the global periodic Schauder
theorem, and the change of coordinates is isometric on the stored jets. -/

open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Uniform Schauder control for the genuine linearized Moore equation.
There is no assumed analytic estimate, inverse, or existence premise. -/
theorem uniform_periodic_moore_schauder_oai
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    (r : CoordinateSpace n 4 → ℝ) (hr : ContDiff ℝ 3 r)
    (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    UniformPeriodicMooreSchauderEstimate e b hΩD α := by
  intro lam M hlam hM
  let L := (flattenFourSlots n).symm
  let e' := L.toContinuousLinearEquiv.trans e
  let r' := r ∘ L
  have hgeometry := fourSlot_schauder_geometry e b hr hrp hbounded hreg
  have hΩD' : L ⁻¹' {x | r x < 0} ⊆ L ⁻¹' {x | r x ≤ 0} := preimage_mono hΩD
  obtain ⟨C, hC, hest⟩ := uniform_periodic_schauder (m := n * 4) (by omega)
    e' b hK r' hgeometry.1 hgeometry.2.1 hgeometry.2.2.1 hgeometry.2.2.2
    (hΩD := hΩD') hα hα1 hlam hM.le hM.le
  refine ⟨C, hC, ?_⟩
  intro ψ hψ _hψp _hpos hlower hnorm hholder B hB F hFn hFh U _hUD u hu hup hu0 hU0 hU1 hU2 heq
  let A := fun x => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let A' := fun x => isometryConjugate L (A (L x))
  have hAc : Continuous A := continuous_moore_schauder_coefficient (hψ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  have hA'c : Continuous A' := continuous_isometryConjugate_field L A hAc
  have hA's : ∀ x, r' x ≤ 0 → (A' x).toLinearMap.IsSymmetric := by
    intro x _
    exact isometryConjugate_isSymmetric L _ (detRealOperator_isSymmetric _)
  have hA'l : ∀ x, r' x ≤ 0 → ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A' x v) := by
    intro x hx v
    calc
      lam * ‖v‖ ^ 2 = lam * ‖L v‖ ^ 2 := by rw [L.norm_map]
      _ ≤ inner ℝ (L v) (A (L x) (L v)) := hlower (L x) hx (L v)
      _ = inner ℝ (A (L x) (L v)) (L v) := real_inner_comm _ _
      _ = inner ℝ (A' x v) v := (inner_isometryConjugate L (A (L x)) v v).symm
      _ = inner ℝ v (A' x v) := real_inner_comm _ _
  have hA'n : ∀ x, r' x ≤ 0 → ‖A' x‖ ≤ M := by
    intro x hx
    simpa only [A', norm_isometryConjugate] using hnorm (L x) hx
  have hA'u : ∀ x, r' x ≤ 0 → ∀ v, inner ℝ v (A' x v) ≤ M * ‖v‖ ^ 2 := by
    intro x hx v
    exact inner_operator_upper_of_norm_le _ (hA'n x hx) v
  have hA'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      ‖A' x - A' y‖ ≤ M * dist x y ^ α := by
    intro x hx y hy
    exact isometryConjugate_holder L A hholder hx hy
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  obtain ⟨W, hwu, hWnorm, hW0, hW1, hW2⟩ :=
    exists_C2Holder_isometry_pullback hΩ hΩD hα.le L u hu U hU0 hU1 hU2
  have hwperiodic : LatticePeriodic e' b (u ∘ L) := hup.comp_domain_equiv L.toContinuousLinearEquiv
  have hwzero : ∀ x, r' x = 0 → (u ∘ L) x = 0 := by
    intro x hx
    change r (L x) = 0 at hx
    exact hu0 (L x) hx.le (not_lt.mpr hx.ge)
  have hF'n : ∀ x, r' x ≤ 0 → |(F ∘ L) x| ≤ B := by
    intro x hx
    exact hFn ⟨L x, hx⟩
  have hF'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      |(F ∘ L) x - (F ∘ L) y| ≤ B * dist x y ^ α := by
    intro x hx y hy
    simpa only [Function.comp_apply, Subtype.dist_eq, L.isometry.dist_eq] using
      hFh ⟨L x, hx⟩ ⟨L y, hy⟩
  have heq' : ∀ x, r' x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A' (u ∘ L) x = (F ∘ L) x := by
    intro x hx
    rw [ellipticTrace_isometry_pullback L A u (hu.of_le (by norm_num))]
    exact ellipticTrace_eq_of_moore_jet_equation
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (hu.of_le (by norm_num)) U hU2 F heq (L x) hx
  have hWvalue : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value W‖ ≤ ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    rw [hW0, ← hU0 ⟨L x, x.property⟩]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _
  calc
    ‖U‖ = ‖W‖ := hWnorm.symm
    _ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value W‖) :=
      hest A' hA'c hA's hA'l hA'u hA'n hA'h (u ∘ L) hwu hwperiodic hwzero
        (F ∘ L) B hB hF'n hF'h heq' W hW0 hW1 hW2
    _ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hWvalue) hC.le

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Dirichlet.uniform_periodic_moore_schauder_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Dirichlet.uniform_periodic_moore_schauder_oai.{u_1, u_2, u_3}
