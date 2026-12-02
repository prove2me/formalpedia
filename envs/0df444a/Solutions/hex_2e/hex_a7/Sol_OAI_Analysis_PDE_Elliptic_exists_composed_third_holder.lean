-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.exists_composed_third_holder
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:41.940305+00:00
-- url     : https://prove2.me/submissions/e013cf4e-01c7-4314-b142-34d673b59854

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_ChainRule
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual third Fréchet derivative under a boundary coordinate change. -/

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

theorem third_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 3 f (g x)) (hg : ContDiffAt ℝ 3 g x) (q v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x q v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)
        (fderiv ℝ g x q) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ (fderiv ℝ g) x q v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x v) (fderiv ℝ (fderiv ℝ g) x q w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x q) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x q v w) := by
  have hfd : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf₁ : ContDiffAt ℝ 2 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have ha := (hf₂.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd.hasFDerivAt
  have hb := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hc := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd.hasFDerivAt
  have he := ((hg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hright := ((ha.clm_apply hb).clm_apply hc).add (hd.clm_apply he)
  have hfg : ContDiffAt ℝ 3 (fun y => f (g y)) x := hf.comp x hg
  have hfg₁ : ContDiffAt ℝ 2 (fderiv ℝ (fun y => f (g y))) x :=
    hfg.fderiv_right (by norm_num)
  have hfg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hfg₁.fderiv_right (by norm_num)
  have hleft := ((hfg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fun z => f (g z))) y v w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ g) y v w)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))]
      with y hgy hfy
    exact second_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hval := congrArg (fun L => L q) hder
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, zero_add,
    add_zero, add_assoc, add_left_comm, add_comm] using hval

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_CompositionHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hölder control of the exact third-order coordinate-change formula. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFieldSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFieldThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdComposeFieldThirdSpace
omit [FiniteDimensional ℝ E] in
theorem holderThirdComposeComponent_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {q v w : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖holderThirdComposeComponent hα D H T J K L q v w‖ ≤
      8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖ := by
  have hpair (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H a) b‖ ≤ 4*‖H‖*‖a‖*‖b‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2*(2*‖H‖*‖a‖)*‖b‖ := by
        gcongr
        exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα H a
      _ = _ := by ring
  have htriple (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T a) b) c‖ ≤
        8*‖T‖*‖a‖*‖b‖*‖c‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2*(2*(2*‖T‖*‖a‖)*‖b‖)*‖c‖ := by
        gcongr
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        gcongr
        exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα T a
      _ = _ := by ring
  have hKn (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate K a) b‖ ≤ ‖K‖ :=
    (holderEvaluate_norm_le _ hb).trans (holderEvaluate_norm_le _ ha)
  let a := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w)
  let b := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w)
  let c := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w)
  let d := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w)
  let e := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)
  have ha : ‖a‖ ≤ 8*‖T‖*‖J‖^3 := by
    apply (htriple _ _ _).trans
    calc
      _ ≤ 8*‖T‖*‖J‖*‖J‖*‖J‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hq
        · exact holderEvaluate_norm_le _ hv
        · exact holderEvaluate_norm_le _ hw
      _ = _ := by ring
  have hb : ‖b‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    gcongr
    · exact hKn q v hq hv
    · exact holderEvaluate_norm_le _ hw
  have hc : ‖c‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hv
        · exact hKn q w hq hw
      _ = _ := by ring
  have hd : ‖d‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hq
        · exact hKn v w hv hw
      _ = _ := by ring
  have he : ‖e‖ ≤ 2*‖D‖*‖L‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (holderEvaluate_norm_le _ hw).trans
      ((holderEvaluate_norm_le _ hv).trans (holderEvaluate_norm_le _ hq))
  change ‖a+b+c+d+e‖ ≤ _
  linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d,
    norm_add_le (a+b+c+d) e]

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

theorem clm_norm_le_sum_basis {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have he : L x = ∑ i, inner ℝ (b i) x • L (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul]
  rw [he]
  calc
    _ ≤ ∑ i, ‖inner ℝ (b i) x • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) x
    _ = _ := by rw [← Finset.mul_sum]; ring

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Tangential third derivatives and the recovered pure-normal entry
control the complete third derivative tensor, including its oscillation. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorSecondSpace
theorem trilinear_norm_le_of_coordinate_bound
    (T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ)
    {M : ℝ}
    (h : ∀ i j k, |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)| ≤ M) :
    ‖T‖ ≤ (Fintype.card I : ℝ)^3 * M := by
  calc
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ := by
      simpa only [EuclideanSpace.basisFun_apply] using
        OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) T
    _ ≤ ∑ _i : I, ∑ _j : I, ∑ _k : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) (T (EuclideanSpace.single i 1))
      simp only [EuclideanSpace.basisFun_apply] at h₁
      apply h₁.trans
      apply Finset.sum_le_sum
      intro j _
      have h₂ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ)
        (T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      simp only [EuclideanSpace.basisFun_apply] at h₂
      apply h₂.trans
      apply Finset.sum_le_sum
      intro k _
      simpa only [EuclideanSpace.basisFun_apply, Real.norm_eq_abs] using h i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;> ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_ComposeTensor
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The complete third tensor, with a quantitative Hölder norm, under a
fixed nonlinear boundary chart. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldThirdSpace
theorem exists_trilinear_holder_of_coordinates {S : Set E} {α C : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (t : S → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (hRn : ∀ i j k, ‖R i j k‖ ≤ C)
    (hRv : ∀ i j k (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i j k) x =
      t x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = t x) ∧ ‖P‖ ≤ (Fintype.card I : ℝ)^3*C := by
  let N := (Fintype.card I : ℝ)^3*C
  have hN : 0 ≤ N := by dsimp only [N] <;> positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply trilinear_norm_le_of_coordinate_bound
    intro i j k
    rw [← hRv i j k x, ← Real.norm_eq_abs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hRn i j k)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^3*(C*dist x y^α) := by
        apply trilinear_norm_le_of_coordinate_bound
        intro i j k
        simp only [sub_apply]
        rw [← hRv i j k x, ← hRv i j k y, ← Real.norm_eq_abs]
        exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k) (Real.rpow_nonneg dist_nonneg α))
      _ = N*dist x y^α := by dsimp only [N] <;> ring
  let P : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα P hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα P hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN hn) le_rfl)

theorem third_composition_bound_nonneg {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ 8*c*d^3 + 12*b*e*d + 2*a*f := by positivity

omit [DecidableEq I] in
theorem continuous_third_composition {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  exact h₂.continuous_fderiv one_ne_zero

theorem thirdBasisComponent_norm {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α) (i j k : I) :
    ‖thirdBasisComponent hα D H T J K L i j k‖ ≤
      8*‖T‖*‖J‖^3+12*‖H‖*‖K‖*‖J‖+2*‖D‖*‖L‖ :=
  holderThirdComposeComponent_norm_le (X := S) («E» := E) hα D H T J K L
    (by simp) (by simp) (by simp)

theorem thirdBasisComponent_value {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α) (i j k : I) (x : S) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (thirdBasisComponent hα D H T J K L i j k) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single i 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single j 1)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single j 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single i 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) := rfl

theorem exists_third_holder_of_chain_formula {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (t : S → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (ht : Continuous t)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (heq : ∀ (x : S) (q v w : E), t x q v w =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x q) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x q v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x q w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x q) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x v w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x q v w)) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = t x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  let C := 8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖
  have hC : 0 ≤ C := third_composition_bound_nonneg
    (norm_nonneg D) (norm_nonneg H) (norm_nonneg T) (norm_nonneg J) (norm_nonneg K) (norm_nonneg L)
  let R : I → I → I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α := thirdBasisComponent hα D H T J K L
  have hRn (i j k : I) : ‖R i j k‖ ≤ C :=
    thirdBasisComponent_norm hα D H T J K L i j k
  have hRv (i j k : I) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i j k) x =
      t x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
    exact (thirdBasisComponent_value hα D H T J K L i j k x).trans
      (heq x _ _ _).symm
  exact exists_trilinear_holder_of_coordinates (I := I) hα hC t ht R hRn hRv

theorem exists_composed_third_holder_oai {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  apply exists_third_holder_of_chain_formula hα _
    ((continuous_third_composition hu hG).comp continuous_subtype_val) D H T J K L
  intro x q v w
  rw [hD, hH, hT, hJ, hK, hL]
  exact third_fderiv_comp hu.contDiffAt hG.contDiffAt q v w

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.PDE.Elliptic.exists_composed_third_holder_oai.{u_1} := @OAI.Analysis.PDE.Elliptic.exists_composed_third_holder_oai.{u_1}
