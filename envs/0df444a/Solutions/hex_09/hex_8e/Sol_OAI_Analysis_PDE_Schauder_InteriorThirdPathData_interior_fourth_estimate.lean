-- Prove2me | solution 1 for OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:00:15.790379+00:00
-- url     : https://prove2.me/submissions/4dd42f74-27a5-454c-947d-9028a05abc16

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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Theorems.hex_51.hex_1d.Thm_OAI_Analysis_PDE_Elliptic_exists_quadrilinear_holder_of_coordinates
import Theorems.hex_0a.hex_5d.Thm_OAI_Analysis_PDE_Schauder_InteriorThirdPathData_uniform_remainder_double_field_bounds

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual third Fréchet derivatives and the derivative of the quaternionic Hessian. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet
open scoped Matrix Matrix.Norms.Elementwise

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Lattice
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem finite_latticeShiftHom_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖latticeShiftHom e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖latticeShiftHom e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (latticeShiftHom e b z)‖ := by
      simp [latticeShiftHom]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_TangentPeriodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem locallyFinite_vector_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ f (x + L z))) := by
  obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) (subset_tsupport _ hy)
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith

theorem contDiff_vectorPeriodization (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} {q : ℕ∞} (hf : ContDiff ℝ q f) (hc : HasCompactSupport f) :
    ContDiff ℝ q (vectorPeriodization L f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hfin⟩ := locallyFinite_vector_translates L hL hc x
  have heq : vectorPeriodization L f =ᶠ[𝓝 x]
      (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hf.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem vectorPeriodization_add (L : T →+ E) (f : E → F) (k : T) (x : E) :
    vectorPeriodization L f (x + L k) = vectorPeriodization L f x := by
  classical
  simpa only [vectorPeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem vectorPeriodization_eq_self (L : T →+ E) (f : E → F) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → f (x + L z) = 0) :
    vectorPeriodization L f x = f x := by
  classical
  unfold vectorPeriodization
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp

omit [NormedSpace ℝ E] in
theorem continuousLinearMap_vectorPeriodization_eq_zero (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) (A : F →L[ℝ] ℝ) (x : E)
    (hz : ∀ z : T, A (f (x + L z)) = 0) : A (vectorPeriodization L f x) = 0 := by
  classical
  have hs := (locallyFinite_vector_translates L hL hc).point_finite x
  have heq : vectorPeriodization L f x = ∑ z ∈ hs.toFinset, f (x + L z) := by
    apply tsum_eq_sum
    intro z hz
    by_contra hn
    exact hz (hs.mem_toFinset.mpr hn)
  rw [heq, map_sum]
  simp only [hz, Finset.sum_const_zero]

omit [NormedSpace ℝ E] in
/-- A discrete injective period group has a uniform gap from zero. -/
theorem exists_positive_period_gap (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_TangentExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]

/-- A smooth local section of a periodic kernel constraint can be extended
periodically without changing its germ. Compact cutoff and discrete translates
preserve the pointwise linear constraint. -/
theorem exists_periodic_kernel_extension
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : ∀ x ∈ S, ∀ z : T, x + L z ∈ S)
    (A : E → F →L[ℝ] ℝ) (hAp : ∀ x z, A (x + L z) = A x)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hAf : ∀ x ∈ U ∩ S, A x (f x) = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ (∀ x ∈ S, A x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  obtain ⟨d, hd, hgap⟩ := exists_positive_period_gap L hLi hL
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a ha
  let R : ℝ := min (ε/2) (d/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRd : R ≤ d/4 := min_le_right _ _
  let b : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  let φ : E → F := fun x ↦ b x • f x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.smul hf
  have hφzero (x : E) (hx : R ≤ dist x a) : φ x = 0 := by
    simp only [φ, b.zero_of_le_dist hx, zero_smul]
  have hφc : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_closedBall a R)
    intro x hx
    exact hφzero x (le_of_not_ge hx)
  have hφA (x : E) (hx : x ∈ S) : A x (φ x) = 0 := by
    by_cases hdist : dist x a < R
    · have hxU : x ∈ U := hεU (hdist.trans hRε)
      simp only [φ, map_smul, hAf x ⟨hxU, hx⟩, smul_zero]
    · rw [hφzero x (le_of_not_gt hdist), map_zero]
  refine ⟨vectorPeriodization L φ, contDiff_vectorPeriodization L hL hφ hφc,
    fun x z ↦ vectorPeriodization_add L φ z x, ?_, ball a (R/2), isOpen_ball,
    mem_ball_self (by positivity), ?_, ?_⟩
  · intro x hx
    apply continuousLinearMap_vectorPeriodization_eq_zero L hL hφc (A x) x
    intro z
    rw [← hAp x z]
    exact hφA (x + L z) (hS x hx z)
  · intro x hx
    apply hεU
    change dist x a < ε
    have hxR : dist x a < R/2 := hx
    linarith
  · intro x hx
    have hself : φ x = f x := by
      change b x • f x = f x
      rw [b.one_of_mem_closedBall (show dist x a ≤ R/2 from le_of_lt hx), one_smul]
    rw [← hself]
    apply vectorPeriodization_eq_self
    intro z hz
    apply hφzero
    have htriangle : ‖L z‖ ≤ dist (x + L z) a + dist x a := by
      have ht := dist_triangle (x + L z) a x
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_sub_rev] using ht
    have hzlower := hgap z hz
    have hxR : dist x a < R/2 := hx
    linarith

variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem exists_latticePeriodic_tangent_extension
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → E) (hf : ContDiff ℝ ∞ f)
    (htan : ∀ x ∈ U, r x = 0 → fderiv ℝ r x (f x) = 0) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat g ∧
      (∀ x, r x = 0 → fderiv ℝ r x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  let L := latticeShiftHom e lat
  have hshift (x : E) (z : Submodule.span ℤ (Set.range lat)) :
      x + L z = e.symm ((e x).1 + (z : P), (e x).2) := by
    change x + e.symm ((z : P), 0) = _
    simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hLi : Function.Injective L := by
    intro z w h
    apply Subtype.ext
    have he := congrArg (fun x : E ↦ (e x).1) h
    simpa only [L, latticeShiftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply] using he
  obtain ⟨g, hg, hgp, hgt, hlocal⟩ := exists_periodic_kernel_extension L hLi
    (finite_latticeShiftHom_norm e lat) {x | r x = 0}
    (by
      intro x hx z
      change r (x + L z) = 0
      rw [hshift, hrp x z]
      exact hx)
    (fderiv ℝ r) (by intro x z; rw [hshift]; exact hrp.fderiv x z)
    hU ha f hf (fun x hx ↦ htan x hx.1 hx.2)
  refine ⟨g, hg, ?_, hgt, hlocal⟩
  intro x z
  rw [← hshift]
  exact hgp x z

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_DirichletInteriorPeriodicFields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {E I P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Every finite family of constant directions near an interior point can
be realized by globally smooth periodic fields tangent to the whole boundary. -/
theorem exists_interior_periodic_constant_fields
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {r : E → ℝ}
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) {a : E} (ha : r a < 0)
    (v : I → E) :
    ∃ ρ > 0, ∃ T : I → E → E,
      closedBall a ρ ⊆ {x | r x < 0} ∧
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i x, x ∈ closedBall a ρ → T i =ᶠ[𝓝 x] fun _ => v i) := by
  classical
  have hU : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  have hex (i : I) := exists_latticePeriodic_tangent_extension e lat r hrp hU ha
    (fun _ => v i) contDiff_const (by
      intro x hx hz
      have hneg : r x < 0 := hx
      exact (ne_of_lt hneg hz).elim)
  choose T hT hTp hTtan O hO haO hOU hTO using hex
  let W := {x | r x < 0} ∩ ⋂ i, O i
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite hO)
  have haW : a ∈ W := ⟨ha,mem_iInter.mpr haO⟩
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW a haW
  have hball : closedBall a (δ/2) ⊆ W := by
    intro x hx
    exact hδW (lt_of_le_of_lt hx (half_lt_self hδ))
  refine ⟨δ/2,half_pos hδ,T,fun x hx => (hball hx).1,hT,hTp,hTtan,?_⟩
  intro i x hx
  have hxi : x ∈ O i := mem_iInter.mp (hball hx).2 i
  filter_upwards [(hO i).mem_nhds hxi] with y hy
  exact hTO i hy

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_HolderPullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Isometric pullback of the actual Hölder Banach spaces. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)

end OAI.Analysis.PDE.Schauder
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LowerJetHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual local derivative bounds as Hölder fields. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem exists_holder_field_of_bounds {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : HolderMap S F α, (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

theorem exists_fixed_holder_on_compact [ProperSpace E] {S : Set E}
    (hS : IsCompact S) (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x := by
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound f hf hS hα hα1
  obtain ⟨P, hP, _⟩ := exists_holder_field_of_bounds hα hC.le f hf.continuous.continuousOn hn
    (fun x hx y hy => by simpa only [dist_eq_norm] using hh x hx y hy)
  exact ⟨P, hP⟩

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Hölder bounds for the lower-order commutator. The coefficient
and solution enter only through their existing C^α first and second jets. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder InnerProductSpace

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

omit [FiniteDimensional ℝ E] in
theorem holderEvaluate_norm_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖holderEvaluate A v‖ ≤ ‖A‖ := by
  have hb : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L])
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ A).trans (by nlinarith [norm_nonneg A])

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_HolderComponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Finite directional Hölder estimates control the full derivative tensor. -/

noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

theorem third_derivative_directional_hessian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x := by
  ext i j
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) i j y
  have ht := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v i j x
  rw [he, OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt v i j] at ht

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFourthGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFourthSpace
theorem HasFourthHolderBound.mono {S : Set E} {α : ℝ} {u : E → ℝ} {M N : ℝ}
    (h : HasFourthHolderBound S α u M) (hMN : M ≤ N) : HasFourthHolderBound S α u N := by
  obtain ⟨Q,hQ,hQn⟩ := h
  exact ⟨Q,hQ,hQn.trans hMN⟩

/-- Differentiation in a fixed direction commutes with the full third
derivative of a C⁴ function. Only four derivatives are needed. -/
theorem fourth_derivative_directional_third
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y v) =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) := by
    funext y
    exact OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u (hu.of_le (by norm_num)) y v
  have hd := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_clm_apply ((h₃.differentiable (by norm_num)) x) (differentiableAt_const v)] at hd
  have hc : fderiv ℝ (fun _ : E => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hc, ContinuousLinearMap.comp_zero, zero_add] at hd
  ext w a b
  have hs := ((h₂.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq v w
  have hvw := congrArg (fun L => L w a b) hd
  exact (congrArg (fun L => L a b) hs).trans hvw

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_DoubleHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]

omit [FiniteDimensional ℝ E] in
theorem double_field_constant_germ {u : E → ℝ} {T W : E → E} {v w x : E}
    (hT : T =ᶠ[𝓝 x] fun _ => v) (hW : W =ᶠ[𝓝 x] fun _ => w) :
    fieldDerivative (fieldDerivative u T) W =ᶠ[𝓝 x]
      OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w := by
  have he : fieldDerivative u T =ᶠ[𝓝 x] OAI.Analysis.PDE.Dirichlet.directionalDerivative u v := by
    filter_upwards [hT] with y hy
    change fderiv ℝ u y (T y) = fderiv ℝ u y v
    rw [hy]
  filter_upwards [he.eventuallyEq_nhds,hW] with y hy hw
  change fderiv ℝ (fieldDerivative u T) y (W y) =
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) y w
  rw [hy.fderiv_eq,hw]

attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder3Space
local instance doubleHolder4Group_rda733c_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder4Space_rda733c_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
/-- Hessian bounds for every twice-coordinate derivative reconstruct the
whole fourth derivative; no prior fourth-order Hölder bound is used. -/
theorem exists_fourth_holder_of_double_derivatives
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (B : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ i j (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)) (b j))) x)
    (hBn : ∀ p, ‖B p‖ ≤ M) :
    HasFourthHolderBound S α u ((Fintype.card I : ℝ)^4*M) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  apply exists_quadrilinear_holder_of_coordinates b hα hM _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderEvaluate (holderEvaluate (B (i,j)) (b k)) (b l))
  · intro i j k l
    exact (holderEvaluate_norm_le _ (b.norm_eq_one l).le).trans
      ((holderEvaluate_norm_le _ (b.norm_eq_one k).le).trans (hBn (i,j)))
  · intro i j k l x
    rw [value_holderEvaluate,value_holderEvaluate,hB,Function.comp_apply,
      fourth_derivative_directional_third u hu,
      OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _)]

omit [FiniteDimensional ℝ E] in
/-- On a neighborhood where the periodic fields are constant, their
twice-field Hessian estimates are exactly the coordinate estimates. -/
theorem fourth_holder_of_constant_field_germs
    (b : OrthonormalBasis I ℝ E) {K S : Set E} (hSK : S ⊆ K) {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → E → E)
    (hT : ∀ i (x : S), T i =ᶠ[𝓝 (x : E)] fun _ => b i)
    (hB : ∀ i j, HasDoubleFieldHolderBound K α u (T i) (T j) M) :
    HasFourthHolderBound S α u ((Fintype.card I : ℝ)^4*M) := by
  classical
  have hh (p : I × I) := hB p.1 p.2
  choose B hBv hBn using hh
  let ι : S → K := fun x => ⟨x,hSK x.property⟩
  have hι : Isometry ι := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rfl
  let B' (p : I × I) := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα ι hι (B p)
  apply exists_fourth_holder_of_double_derivatives b hα hM u hu B'
  · intro i j x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) (ι x) = _
    rw [hBv]
    exact (double_field_constant_germ (hT i x) (hT j x)).fderiv.fderiv_eq
  · intro p
    exact (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα ι hι (B p)).trans (hBn p)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Uniform_DoubleFields
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Calculus.SmoothExtension

variable {E P V ι Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The same global tangential inverse estimates control all fourth
derivatives in the interior, by extending locally constant fields. -/
theorem UniformPeriodicDoubleFieldBounds.interior_fourth_bound
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r : E → ℝ} {α : ℝ}
    {u : Z → E → ℝ} (h : UniformPeriodicDoubleFieldBounds e lat r α u)
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hα : 0 ≤ α) (hu : ∀ z, ContDiff ℝ 4 (u z)) {a : E} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ z,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z) C := by
  classical
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ρ,hρ,T,hball,hT,hTp,hTtan,hTg⟩ :=
    OAI.Analysis.Calculus.SmoothExtension.exists_interior_periodic_constant_fields e lat hr hrp ha (fun i => b i)
  have hb (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :=
    h (T p.1) (T p.2) (hT p.1) (hT p.2) (hTp p.1) (hTp p.2) (hTtan p.1) (hTtan p.2)
  choose M hM hMb using hb
  let N := (∑ p, M p)+1
  have hsum : 0 ≤ ∑ p, M p := Finset.sum_nonneg (fun p _ => (hM p).le)
  have hN : 0 ≤ N := by dsimp [N] <;> linarith
  have hMN (p) : M p ≤ N := by
    have hle : M p ≤ ∑ q, M q :=
      Finset.single_le_sum (fun q _ => (hM q).le) (Finset.mem_univ p)
    dsimp [N]
    linarith
  let C := (Module.finrank ℝ E : ℝ)^4*N+1
  have hC : 0 < C := by dsimp [C] <;> positivity
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro z
  have hlocal : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
      ((Module.finrank ℝ E : ℝ)^4*N) := by
    suffices H : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ)^4*N) by
      simpa only [Fintype.card_fin] using H
    apply OAI.Analysis.PDE.Elliptic.fourth_holder_of_constant_field_germs b
      (K := {x | r x ≤ 0}) (S := closedBall a ρ ∩ {x | r x ≤ 0})
      (fun x hx => hx.2) hα hN (u z) (hu z) T
    · intro i x
      exact hTg i x x.property.1
    · intro i j
      obtain ⟨B,hB,hBn⟩ := hMb (i,j) z
      exact ⟨B,hB,hBn.trans (hMN (i,j))⟩
  exact hlocal.mono (by dsimp [C] <;> linarith)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Subtract
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Subtracting the fixed boundary datum at third order. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubThirdSpace
theorem third_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  have hu₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have h₁ : fderiv ℝ (fun y => u y-v y) = fun y => fderiv ℝ u y-fderiv ℝ v y := by
    funext y
    exact fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  have h₂ : fderiv ℝ (fun y => fderiv ℝ u y-fderiv ℝ v y) =
      fun y => fderiv ℝ (fderiv ℝ u) y-fderiv ℝ (fderiv ℝ v) y := by
    funext y
    exact fderiv_sub (hu₁.differentiable (by norm_num) y) (hv₁.differentiable (by norm_num) y)
  rw [h₁, h₂]
  exact fderiv_sub (hu₂.differentiable one_ne_zero x) (hv₂.differentiable one_ne_zero x)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Subtract
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

private theorem exists_add_holder_bound {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (hT : ‖T‖ ≤ M) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap X F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = OAI.Analysis.Normed.Function.Holder.HolderMap.value T x+OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) ∧
      ‖Q‖ ≤ M+‖B‖ :=
  ⟨T+B,fun _ => rfl,(norm_add_le T B).trans (add_le_add hT le_rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSub4Space
theorem exists_fixed_fourth_holder [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 5 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u)))) :=
    h₃.fderiv_right (by norm_num)
  exact OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hK _ h₄ hα hα1

theorem fourth_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y)))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 3 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := hu₂.fderiv_right (by norm_num)
  have hv₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) := hv₂.fderiv_right (by norm_num)
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) =
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y := by
    funext y
    exact third_fderiv_sub (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) y
  rw [heq]
  exact fderiv_sub (hu₃.differentiable one_ne_zero x) (hv₃.differentiable one_ne_zero x)

theorem restored_fourth_holder {K : Set E} {α M : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hT : HasFourthHolderBound K α (fun y => u y-v y) M)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x) :
    HasFourthHolderBound K α u (M+‖B‖) := by
  obtain ⟨T,hT,hTn⟩ := hT
  obtain ⟨Q,hQ,hQn⟩ := exists_add_holder_bound T B hTn
  refine ⟨Q,?_,hQn⟩
  intro x
  rw [hQ,hT,hB,fourth_fderiv_sub hu hv]
  exact sub_add_cancel _ _

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PathInteriorFourth
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Metric
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4

/-- The full nonlinear potential has a uniform local fourth-order Hölder
bound at every interior point. The radius and constant precede the solution. -/
theorem InteriorThirdPathData.interior_fourth_estimate_oai
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : E} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  have hfields := d.uniform_remainder_double_field_bounds e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hbound⟩ := hfields.interior_fourth_bound hr.continuous hrp hα
    (fun s => s.smooth) ha
  have hc : IsCompact (closedBall a ρ ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a ρ).inter_right (isClosed_le hr.continuous continuous_const)
  obtain ⟨B,hB⟩ := OAI.Analysis.PDE.Elliptic.exists_fixed_fourth_holder hc B₀ hB₀ hα hα1
  refine ⟨ρ,hρ,C+‖B‖,add_pos_of_pos_of_nonneg hC (norm_nonneg B),?_⟩
  intro s
  have heq : (fun y => (B₀ y+s.u y)-B₀ y) = s.u := by funext y; ring
  have hsub : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
      (fun y => (B₀ y+s.u y)-B₀ y) C := by
    rw [heq]
    exact hbound s
  exact OAI.Analysis.PDE.Elliptic.restored_fourth_holder ((hB₀.of_le (by norm_num)).add s.smooth)
    (hB₀.of_le (by norm_num)) hsub B hB

end OAI.Analysis.PDE.Schauder
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate_oai.{u_1, u_2, u_3}
