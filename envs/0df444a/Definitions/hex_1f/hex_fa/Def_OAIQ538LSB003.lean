-- Prove2me | Definitions.hex_1f.hex_fa.Def_OAIQ538LSB003
-- name    : OAIQ538LSB003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:11:12.196365+00:00
-- url     : https://prove2.me/theorems/1ffaa8d2-ea28-5230-95ac-44093669a8ab
-- title:
--   Definitions bundle OAIQ538LSB003 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 274 declarations of OpenAI's Lean: 221 definitions, 1 inductive type or structure and 52 theorems. The definitions and types are `OAI.Analysis.PDE.Elliptic.fourthComposeTensor1Space`, `OAI.Analysis.PDE.Elliptic.fourthComposeTensor2Space`, `OAI.Analysis.PDE.Elliptic.fourthFixed1Space`, `OAI.Analysis.PDE.Elliptic.fourthFixed2Space`, `OAI.Analysis.PDE.Elliptic.fourthJetFirstGroup`, `OAI.Analysis.PDE.Elliptic.fourthJetFirstSpace`, `OAI.Analysis.PDE.Elliptic.fourthJetSecondGroup`, `OAI.Analysis.PDE.Elliptic.fourthJetSecondSpace`, `OAI.Analysis.PDE.Elliptic.fourthJetThirdGroup`, `OAI.Analysis.PDE.Elliptic.fourthJetThirdSpace`, `OAI.Analysis.PDE.Elliptic.fourthPull1Group`, `OAI.Analysis.PDE.Elliptic.fourthPull1Space`, `OAI.Analysis.PDE.Elliptic.fourthPull2Space`, `OAI.Analysis.PDE.Elliptic.fourthPullMap1Group`, `OAI.Analysis.PDE.Elliptic.fourthPullMap1Space`, `OAI.Analysis.PDE.Elliptic.fourthPullMap2Group`, `OAI.Analysis.PDE.Elliptic.fourthPullMap2Space`, `OAI.Analysis.PDE.Elliptic.fourthPullMap3Group`, `OAI.Analysis.PDE.Elliptic.fourthPullMap3Space`, `OAI.Analysis.PDE.Elliptic.fourthPullMap4Group`, `OAI.Analysis.PDE.Elliptic.fourthPullMap4Space`, `OAI.Analysis.PDE.Elliptic.fourthSub1Group`, `OAI.Analysis.PDE.Elliptic.fourthSub1Space`, `OAI.Analysis.PDE.Elliptic.fourthSub2Group`, `OAI.Analysis.PDE.Elliptic.fourthSub2Space`, `OAI.Analysis.PDE.Elliptic.fourthSub3Group`, `OAI.Analysis.PDE.Elliptic.fourthSub3Space`, `OAI.Analysis.PDE.Elliptic.fourthSub4Group`, `OAI.Analysis.PDE.Elliptic.fourthSub4Space`, `OAI.Analysis.PDE.Elliptic.fourthTanFirstGroup`, `OAI.Analysis.PDE.Elliptic.fourthTanFirstSpace`, `OAI.Analysis.PDE.Elliptic.fourthTanSecondGroup`, `OAI.Analysis.PDE.Elliptic.fourthTanSecondSpace`, `OAI.Analysis.PDE.Elliptic.fourthTanThirdGroup`, `OAI.Analysis.PDE.Elliptic.fourthTanThirdSpace`, `OAI.Analysis.PDE.Elliptic.hessianCongruence`, `OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions`, `OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1`, `OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions`, `OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions_1` and 182 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `PDE_Elliptic_Boundary_Chart_Recovery`, `PDE_Elliptic_Boundary_Chart_Source`, `PDE_Elliptic_Boundary_Curvature`, `PDE_Elliptic_Boundary_Fourth_ChainRule`, `PDE_Elliptic_Boundary_Fourth_ChartJets`, `PDE_Elliptic_Boundary_Fourth_ComposeTensor`, `PDE_Elliptic_Boundary_Fourth_Jet`, `PDE_Elliptic_Boundary_Fourth_PhysicalData`, `PDE_Elliptic_Boundary_Fourth_Pullback`, `PDE_Elliptic_Boundary_Fourth_Subtract`, `PDE_Elliptic_Boundary_Fourth_Tangential`, `PDE_Elliptic_Boundary_HalfBall`, `PDE_Elliptic_Boundary_HalfPatchClosure`, `PDE_Elliptic_Boundary_InverseFourthHolder`, `PDE_Elliptic_Boundary_InverseSubtractedFourth`, `PDE_Elliptic_Boundary_InverseSubtractedHolder`, `PDE_Elliptic_Boundary_InverseThirdHolder`, `PDE_Elliptic_Boundary_PathLowerAssembly`, `PDE_Elliptic_Boundary_Schauder_Curvature`, `PDE_Elliptic_Boundary_Schauder_Trace`, `PDE_Elliptic_Boundary_SubtractedChartHolder`, `PDE_Elliptic_Boundary_Third_ChartHolder`, `PDE_Elliptic_Boundary_Third_CompositionHolder`, `PDE_Elliptic_Boundary_Third_Coverage`, `PDE_Elliptic_Boundary_Third_Jet`, `PDE_Elliptic_Boundary_Third_LocalRecovery`, `PDE_Elliptic_Boundary_Third_LocalSchauder`, `PDE_Elliptic_Boundary_Third_NormSchauder`, `PDE_Elliptic_Boundary_Third_Schauder`, `PDE_Elliptic_Boundary_Third_Subtract`, `PDE_Elliptic_Calculus_Boundary_ChartFields`, `PDE_Elliptic_Calculus_Boundary_RemainderJets`, `PDE_Elliptic_Calculus_Boundary_ThirdEstimate`, `PDE_Elliptic_Calculus_Boundary_ThirdReturn`, `PDE_Elliptic_Contact`, `PDE_Elliptic_FrameDecomposition`, `PDE_Elliptic_LaminarCover`, `PDE_Elliptic_NegativeABP`, `PDE_Elliptic_Quadratic`, `PDE_Elliptic_TraceDual`, `PDE_Green_GreenOperator`, `PDE_Green_ParametricIntegral`, `PDE_Green_Physical_Change`, `PDE_Green_Physical_TimeBox`, `PDE_Green_SecondGreen`, `PDE_Green_SmallGreen`, `PDE_Nonlinear_CutoffJet`, `PDE_Nonlinear_LocalHolder`, `PDE_Schauder_Boundary_Jet_LiftAssembly`, `PDE_Schauder_Boundary_Jet_LiftBoundary`, `PDE_Schauder_Boundary_Jet_LiftBounded`, `PDE_Schauder_Boundary_Jet_LiftCalculus`, `PDE_Schauder_Boundary_Jet_LiftCompact`, `PDE_Schauder_Boundary_Jet_LiftContinuous`, `PDE_Schauder_Boundary_Jet_LiftData`, `PDE_Schauder_Boundary_Jet_LiftHolder`, `PDE_Schauder_Boundary_Jet_LiftNorms`, `PDE_Schauder_Boundary_Jet_LiftPullback`, `PDE_Schauder_Boundary_Jet_LiftRaw`, `PDE_Schauder_Boundary_Jet_LiftScale`, `PDE_Schauder_Boundary_Jet_LiftSecond`, `PDE_Schauder_Boundary_Jet_LiftTaylor`, `PDE_Schauder_Boundary_Jet_LiftThird`, `PDE_Schauder_Calculus_Boundary_AffineDerivatives`, `PDE_Schauder_Calculus_Boundary_KernelJets`, `PDE_Schauder_Calculus_Boundary_MollifierSmooth`, `PDE_Schauder_Calculus_Boundary_MollifierThree`, `PDE_Schauder_Calculus_Boundary_MollifierUnit`, `PDE_Schauder_Calculus_Boundary_Reflection`, `PDE_Schauder_Calculus_Schauder_BallMoments`, `PDE_Schauder_Dirichlet_PointwiseSchauderCover`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ538LSB006` and `OAIQ538LSB007`; the statements `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_third_holder` and `OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields`; the proofs of `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_third_holder`, `OAI.Analysis.PDE.Elliptic.fourth_fderiv_comp` and `OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields`.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory at commit 3344da5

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

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Contact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interior points admitting their own tangent plane as a global lower
support over `K`. -/
def lowerContactSet (K : Set E) (f : E → ℝ) : Set E :=
  {y | y ∈ interior K ∧ ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z}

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

def traceRight (H : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E (T.comp H).toLinearMap
  map_add' T U := by
    change LinearMap.trace ℝ E
      (T.toLinearMap.comp H.toLinearMap + U.toLinearMap.comp H.toLinearMap) = _
    exact map_add _ _ _
  map_smul' c T := by
    change LinearMap.trace ℝ E (c • T.toLinearMap.comp H.toLinearMap) = _
    exact map_smul _ _ _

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

open InnerProductSpace
open scoped Matrix ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def hessianCongruence (Q H : E →L[ℝ] E) : E →L[ℝ] E := Q.adjoint.comp (H.comp Q)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Source
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The genuine vector-field commutator has a uniformly controlled
Hölder extension to a closed chart for every bounded C²,α potential.
No third derivatives of the potential occur in the bound. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance sourceFirstGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance sourceFirstSpace_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance sourceSecondGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceSecondSpace_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Quadratic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def quadraticBarrier (z : E) (R : ℝ) (x : E) : ℝ := R ^ 2 - ‖x - z‖ ^ 2

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfBall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Propagation of a positive interior lower bound to the flat boundary.
The translated annuli and their containment are proved explicitly. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

def openHalfBall (v : E) : Set E := {x | ‖x‖ < 1 ∧ 0 < inner ℝ v x}

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_NegativeABP
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The negative portion of the lower contact set. Restricting to this
portion is important for the level-set growth argument. -/
def negativeContactSet (K : Set E) (f : E → ℝ) : Set E :=
  lowerContactSet K f ∩ {x | f x < 0}

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_LaminarCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X I : Type*}

def maximalMembers (Q : I → Set X) (S : Set I) : Set I :=
  {i | i ∈ S ∧ ∀ j ∈ S, Q i ⊆ Q j → j = i}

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

local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_solutions : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_solutions_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChainRule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fourth derivatives under a fixed nonlinear coordinate change. -/

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def thirdChainFunction (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)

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

local instance schauderCurvatureSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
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

def ballWeight (ρ : ℝ → ℝ) (R t : ℝ) : ℝ := (Iio R).indicator ρ t

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_LocalHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Extension by zero of a Hölder field whose support is strictly inside a ball. -/

noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder

theorem holder_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
  have hgap : 0 < (R - r) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C + 2 * M / (R - r) ^ α := by positivity
  have hout (x y : E) (hx : x ∉ closedBall x₀ R) :
      ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
    have hxr : x ∉ closedBall x₀ r := fun h => hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R - r ≤ ‖x - y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx', ht, hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2 * M ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
        calc
          _ = (2 * M / (R - r) ^ α) * (R - r) ^ α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub, norm_neg]
      calc
        ‖f y‖ ≤ M := hb y
        _ ≤ 2 * M := by linarith only [hM]
        _ ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hy, sub_zero, norm_zero]
      positivity
  intro x y
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hy
  · exact hout x y hx

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_CutoffJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A compactly supported C²,α localization with its genuine global Hölder jets. -/

noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder

local instance cutoffFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance cutoffFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

def cutoffCommutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  u x • fderiv ℝ (fderiv ℝ χ) x +
    (fderiv ℝ χ x).smulRight (fderiv ℝ u x) +
    (fderiv ℝ u x).smulRight (fderiv ℝ χ x)

theorem contDiff_cutoffCommutator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (cutoffCommutator χ u) := by
  have hDχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hDDχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hDχ.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((hu.of_le (by norm_num)).smul hDDχ).add
    ((hDχ.of_le (by norm_num)).smulRight hDu)).add
    (hDu.smulRight (hDχ.of_le (by norm_num)))

theorem hasCompactSupport_cutoffCommutator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχc : HasCompactSupport χ) :
    HasCompactSupport (cutoffCommutator χ u) := by
  apply hχc.mono'
  intro x hx
  by_contra hnot
  apply hx
  ext v w
  have hD : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hDD : fderiv ℝ (fderiv ℝ χ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hnot (tsupport_fderiv_subset ℝ h))
  simp [cutoffCommutator, hD, hDD]

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

local instance fourthFixed1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthFixed1Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthFixed2Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Green's identity for actual divergence-free real second-order operators. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory Measure

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def realFlux (d : I → E) (K : I → I → E → ℝ) (v : E → ℝ) (i : I) (x : E) : ℝ :=
  ∑ j, K i j x * fderiv ℝ v x (d j)

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ComposeTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]

local instance fourthComposeTensor1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor1Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor2Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance


end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Schauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Closing the normal component of the third-order Schauder estimate.
The full tensor bound is linear in the tangential Hessian bounds and the
known normal differentiated source. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance thirdSchauderFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The full third derivative as an actual Hölder field, reconstructed from
tangential Schauder jets and the normal differentiated equation. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance thirdJetFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Nonlinear

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance fourthJetFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthJetFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Tangential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance fourthTanFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthTanFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthTanSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTanSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTanThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTanThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_LocalRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Schauder

local instance thirdRecoveryFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoveryFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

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

def secondTrace (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : E :=
  ∑ i, D (A (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ChartFields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Chart coefficient fields from an actual Hölder coefficient on the
physical closed domain. No continuity off that domain is assumed. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance sourceChartEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceChartEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_PhysicalData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {m : ℕ}
local instance physicalFourth1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_CompositionHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hölder control of the exact third-order coordinate-change formula. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

local instance thirdComposeFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseThirdHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Returning a third-order boundary estimate to physical coordinates,
with constants independent of the solution. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

local instance inverseThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseThirdFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance inverseThirdFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance inverseThirdFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseThirdFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseThirdFieldThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseThirdFieldThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Pullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

local instance fourthPull1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthPull1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthPull2Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Space_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPullMap1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthPull4Space_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPullMap1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthPullMap2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthPullMap2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthPullMap3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthPullMap3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthPullMap4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthPullMap4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance thirdSubFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdSubFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdSubSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdSubSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdSubThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdSubThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Subtract
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local instance fourthSub1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthSub1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthSub2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfPatchClosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The full closed half-ball, including its spherical edge, is the
closure of the positive open half-ball. -/

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

def positiveCoordinateHalfPatch (k : Fin m) : Set X :=
  ball 0 (1/2) ∩ {x | 0 < x k}

section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def positiveIsometryHalfPatch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) : Set E :=
  e.symm ⁻¹' positiveCoordinateHalfPatch k

end Isometry
end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseFourthHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

local instance inverseFourthScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar2Group_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseSubtractedFourth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance inverseSubFourth1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseSubtractedHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Restoring the fixed boundary datum after returning a local estimate
through the inverse chart. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance inverseSubFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseSubFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseSubSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSubThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_ChartHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform transport of the actual third derivative through a fixed
smooth boundary chart. The coefficient of the unknown third-jet norm is
independent of the solution. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

local instance thirdChartFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdChartFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdChartThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdChartThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdChartFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance thirdChartFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance thirdChartFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdChartFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdChartFieldThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdChartFieldThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SubtractedChartHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The third-jet norm after flattening and subtraction of fixed boundary
data. Only the original third-jet norm remains as an absorbable error. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance subChartFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance subChartFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance subChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance subChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance subChartThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance subChartThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_RemainderJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance remainderJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance remainderJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PathLowerAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {I A : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance pathLowerAssembly1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Coverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A fixed physical neighborhood for the third-order boundary estimate.
The inverse germ, coverage, and restoration of boundary data are all derived
from the original smooth chart. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance thirdCoverFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdCoverFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdCoverSecondGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCoverSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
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

def normalReflection (e : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection

omit [FiniteDimensional ℝ E] in
theorem normalReflection_apply (e x : E) (he : ‖e‖ = 1) :
    normalReflection e x = x - (2 * inner ℝ e x) • e := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he]
  norm_num [← mul_smul, neg_sub]
  simp [two_smul, two_mul, add_smul]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def liftFirstJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] ℝ :=
  (ℓ x * s x) • ℓ + ((ℓ x) ^ 2 / 2) • D x

def liftSecondJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (s x) • ℓ.smulRight ℓ + (ℓ x) • ((D x).smulRight ℓ + ℓ.smulRight (D x)) +
    ((ℓ x) ^ 2 / 2) • DD x

theorem hasFDerivAt_halfSquare (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2) ((ℓ x) • ℓ) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (ℓ x) (ℓ x) := by
    convert! (hasDerivAt_pow 2 (ℓ x)).div_const 2 using 1 ; norm_num
  exact h.comp_hasFDerivAt x ℓ.hasFDerivAt

theorem hasFDerivAt_quadraticLift (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E)
    (hs : HasFDerivAt s (D x) x) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (liftFirstJet ℓ s D x) x := by
  convert! (hasFDerivAt_halfSquare ℓ x).mul hs using 1
  all_goals try with_reducible_and_instances rfl
  ext v
  simp only [liftFirstJet, add_apply, smul_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_liftFirstJet (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x) :
    HasFDerivAt (liftFirstJet ℓ s D) (liftSecondJet ℓ s D DD x) x := by
  have h1 := (ℓ.hasFDerivAt.mul hs).smul_const ℓ
  have h2 := (hasFDerivAt_halfSquare ℓ x).smul hD
  convert! h1.add h2 using 1
  all_goals try with_reducible_and_instances rfl
  ext v w
  simp only [liftSecondJet, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring

@[simp] theorem liftFirstJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    liftFirstJet ℓ s D x = 0 := by simp [liftFirstJet, hx]

@[simp] theorem liftSecondJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 0) :
    liftSecondJet ℓ s D DD x = (s x) • ℓ.smulRight ℓ := by
  ext v w
  simp [liftSecondJet, hx]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem abs_linear_height_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (x y : E) :
    |ℓ x - ℓ y| ≤ ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm (x - y)).trans (by nlinarith [norm_nonneg (x - y)])

/-- A field with a Hölder boundary jet and the matching scale-invariant
derivative bound is globally Hölder, including pairs crossing the boundary. -/
theorem holder_of_boundary_jet_and_derivative
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (f b : E → F)
    {α A B C : ℝ} (hα : 0 < α) (hαone : α < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (herr : ∀ x, ‖f x - b x‖ ≤ A * |ℓ x| ^ α)
    (htrace : ∀ x y, ‖b x - b y‖ ≤ B * ‖x - y‖ ^ α)
    (hdiff : ∀ x, ℓ x ≠ 0 → DifferentiableAt ℝ f x)
    (hder : ∀ x, ℓ x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C * |ℓ x| ^ (α - 1))
    (x y : E) :
    ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let d := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
  have hscale : 0 ≤ A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B :=
    add_nonneg (mul_nonneg hA (add_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))) hB
  by_cases hnear : 2 * d < |ℓ x|
  · have hheight (z : E) (hz : z ∈ closedBall x d) : d < |ℓ z| := by
      have hz' : ‖x - z‖ ≤ d := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      have hl := abs_linear_height_sub_le ℓ hℓ x z
      have ht : |ℓ x| ≤ |ℓ x - ℓ z| + |ℓ z| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ x - ℓ z) (ℓ z)
      linarith
    have hne (z : E) (hz : z ∈ closedBall x d) : ℓ z ≠ 0 :=
      abs_pos.mp (hd.trans (hheight z hz))
    have hbnd (z : E) (hz : z ∈ closedBall x d) :
        ‖fderiv ℝ f z‖ ≤ C * d ^ (α - 1) := by
      apply (hder z (hne z hz)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos hd (hheight z hz).le (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff z (hne z hz)) hbnd (convex_closedBall x d)
      (mem_closedBall_self hd.le) (show y ∈ closedBall x d by simp [d, dist_eq_norm, norm_sub_rev])
    have hpow : d ^ (α - 1) * d = d ^ α := by
      rw [Real.rpow_sub_one hd.ne', div_mul_cancel₀ _ hd.ne']
    have hsmall : ‖f x - f y‖ ≤ C * d ^ α := by
      rw [norm_sub_rev (f y), norm_sub_rev y] at hmv
      change ‖f x - f y‖ ≤ C * d ^ (α - 1) * d at hmv
      simpa only [mul_assoc, hpow] using hmv
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) hdα)
  · have hheightx : |ℓ x| ≤ 2 * d := le_of_not_gt hnear
    have hheighty : |ℓ y| ≤ 3 * d := by
      have hl := abs_linear_height_sub_le ℓ hℓ y x
      rw [norm_sub_rev y] at hl
      have ht : |ℓ y| ≤ |ℓ y - ℓ x| + |ℓ x| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ y - ℓ x) (ℓ x)
      linarith
    have hxpow := Real.rpow_le_rpow (abs_nonneg (ℓ x)) hheightx hα.le
    have hypow := Real.rpow_le_rpow (abs_nonneg (ℓ y)) hheighty hα.le
    rw [Real.mul_rpow (by norm_num) hd.le] at hxpow hypow
    have ht : ‖f x - f y‖ ≤ ‖f x - b x‖ + ‖b x - b y‖ + ‖f y - b y‖ := by
      calc
        _ ≤ ‖f x - b x‖ + ‖b x - f y‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f x) (b x) (f y)
        _ ≤ _ := by
          have h := dist_triangle (b x) (b y) (f y)
          simp only [dist_eq_norm] at h
          rw [norm_sub_rev (b y)] at h
          linarith
    have hx := herr x
    have hy := herr y
    have hb := htrace x y
    have ha := mul_le_mul_of_nonneg_left hxpow hA
    have ha' := mul_le_mul_of_nonneg_left hypow hA
    change ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * d ^ α
    change ‖b x - b y‖ ≤ B * d ^ α at hb
    nlinarith [mul_nonneg hC hdα]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftTaylor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A quantitative Hölder remainder gives the actual Fréchet derivative.
This is used to identify the jets of the regularized boundary lift on the
hyperplane, where the regularization scale vanishes. -/
theorem hasFDerivAt_of_holder_remainder
    (f : E → F) (L : E →L[ℝ] F) (x : E) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ᶠ y in 𝓝 x,
      ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + α)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto]
  have hmajor : ∀ᶠ y in 𝓝 x,
      ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ α := by
    filter_upwards [hbound] with y hy
    by_cases he : y = x
    · subst y
      simp [Real.zero_rpow hα.ne']
    · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      calc
        _ ≤ ‖y - x‖⁻¹ * (C * ‖y - x‖ ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
        _ = C * ‖y - x‖ ^ α := by
          rw [Real.rpow_add hn, Real.rpow_one]
          field_simp
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr hα.le))
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero' (Filter.Eventually.of_forall (fun y ↦ mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) hmajor ht

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftSecond
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Identification of the second jet from the quantitative first-jet error.
This only uses the Hölder regularity of the prescribed boundary coefficient. -/
theorem hasFDerivAt_boundary_firstJet
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (g b : E → F)
    {α C H : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (_ : 0 ≤ H)
    (hb : ∀ x y, ‖b x - b y‖ ≤ H * ‖x - y‖ ^ α)
    (herr : ∀ y, ‖g y - ℓ y • b y‖ ≤ C * |ℓ y| ^ (1 + α))
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt g (ℓ.smulRight (b x)) x := by
  have hgx : g x = 0 := by
    have ht := herr x
    rw [hx, zero_smul, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + α ≠ 0), mul_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  apply hasFDerivAt_of_holder_remainder _ _ _ hα (C := C + H)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hpow : |ℓ y| ^ (1 + α) ≤ ‖y - x‖ ^ (1 + α) :=
    Real.rpow_le_rpow (abs_nonneg _) hl (by linarith)
  have hp : ‖y - x‖ * ‖y - x‖ ^ α = ‖y - x‖ ^ (1 + α) := by
    by_cases hy : y = x
    · subst y
      simp [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : 1 + α ≠ 0)]
    · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), Real.rpow_one]
  have he : g y - g x - (ℓ.smulRight (b x)) (y - x) =
      (g y - ℓ y • b y) + ℓ y • (b y - b x) := by
    simp only [hgx, sub_zero, ContinuousLinearMap.smulRight_apply, map_sub, hx, smul_sub, zero_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖g y - ℓ y • b y‖ + ‖ℓ y • (b y - b x)‖ := norm_add_le _ _
    _ ≤ C * ‖y - x‖ ^ (1 + α) + ‖y - x‖ * (H * ‖y - x‖ ^ α) := by
      apply add_le_add ((herr y).trans (mul_le_mul_of_nonneg_left hpow hC))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hl (hb y x) (norm_nonneg _) (norm_nonneg _)
    _ = (C + H) * ‖y - x‖ ^ (1 + α) := by
      rw [mul_left_comm ‖y - x‖ H, hp]
      ring

theorem contDiff_two_of_derivative_fields
    (f : E → F) (g : E → E →L[ℝ] F) (h : E → E →L[ℝ] E →L[ℝ] F)
    (hf : ∀ x, HasFDerivAt f (g x) x)
    (hg : ∀ x, HasFDerivAt g (h x) x) (hh : Continuous h) :
    ContDiff ℝ 2 f := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_, ?_⟩
  · intro hn
    norm_num at hn
  · have he : fderiv ℝ f = g := funext (fun x ↦ (hf x).fderiv)
    rw [he]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨h, hh, hg⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_boundary_of_scale_error (ℓ : E →L[ℝ] ℝ) (s b : E → ℝ)
    {α C : ℝ} (hα : 0 < α) (herr : ∀ y, |s y - b y| ≤ C * |ℓ y| ^ α)
    {x : E} (hx : ℓ x = 0) : s x = b x := by
  have he := herr x
  rw [hx, abs_zero, Real.zero_rpow hα.ne', mul_zero] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

omit [NormedSpace ℝ E] in
theorem holder_smul_fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E → ℝ) {α H : ℝ}
    (hb : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α)
    (T : F) (hT : ‖T‖ ≤ 1) (x y : E) :
    ‖b x • T - b y • T‖ ≤ H * ‖x - y‖ ^ α := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |b x - b y| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using hb x y

theorem hasFDerivAt_quadraticLift_boundary
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (s : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ y, |s y| ≤ M)
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (0 : E →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := M / 2) (by norm_num)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hsquare : (ℓ y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hl hl (abs_nonneg (ℓ y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (ℓ y)]
  have hq : 0 ≤ (ℓ y) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero,
    zero_apply, Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
    abs_mul, abs_of_nonneg hq]
  have hmul := mul_le_mul_of_nonneg_left (hs y) hq
  have hmul' := mul_le_mul_of_nonneg_right hsquare hM
  nlinarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftContinuous
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_of_real_holder_bound (f : E → F) {α C : ℝ} (hα : 0 < α)
    (hb : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto f (𝓝 x) (𝓝 (f x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hb y x) ht

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftNorms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance liftDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance liftDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

def crossJetMap (ℓ : E →L[ℝ] ℝ) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip ℓ +
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) ℓ

@[simp] theorem crossJetMap_apply (ℓ D : E →L[ℝ] ℝ) :
    crossJetMap ℓ D = D.smulRight ℓ + ℓ.smulRight D := rfl

theorem norm_crossJetMap_apply_le (ℓ D : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ D‖ ≤ 2 * ‖D‖ := by
  rw [crossJetMap_apply]
  have ht := norm_add_le (D.smulRight ℓ) (ℓ.smulRight D)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply] at ht
  nlinarith [mul_le_mul_of_nonneg_left hℓ (norm_nonneg D)]

theorem norm_crossJetMap_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact fun D ↦ norm_crossJetMap_apply_le ℓ D hℓ

theorem norm_normalTensor_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖ℓ.smulRight ℓ‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  nlinarith [norm_nonneg ℓ]

theorem norm_liftFirstJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      |ℓ x| * |s x - b| + (ℓ x) ^ 2 / 2 * ‖D x‖ := by
  have he : liftFirstJet ℓ s D x - ℓ x • (b • ℓ) =
      (ℓ x * (s x - b)) • ℓ + ((ℓ x) ^ 2 / 2) • D x := by
    ext v
    simp only [liftFirstJet, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hq : 0 ≤ (ℓ x) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hq]
  have ht := mul_le_mul_of_nonneg_left hℓ
    (mul_nonneg (abs_nonneg (ℓ x)) (abs_nonneg (s x - b)))
  exact add_le_add (by simpa only [mul_one] using ht) le_rfl

theorem norm_liftSecondJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      |s x - b| + 2 * |ℓ x| * ‖D x‖ + (ℓ x) ^ 2 / 2 * ‖DD x‖ := by
  have he : liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ =
      (s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x) +
        ((ℓ x) ^ 2 / 2) • DD x := by
    ext v w
    simp only [liftSecondJet, crossJetMap_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  rw [he]
  have ht := norm_add_le ((s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x))
    (((ℓ x) ^ 2 / 2) • DD x)
  have ht' := norm_add_le ((s x - b) • ℓ.smulRight ℓ) ((ℓ x) • crossJetMap ℓ (D x))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at ht'
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))] at ht
  have h1 := mul_le_mul_of_nonneg_left (norm_normalTensor_le ℓ hℓ) (abs_nonneg (s x - b))
  have h2 := mul_le_mul_of_nonneg_left (norm_crossJetMap_apply_le ℓ (D x) hℓ) (abs_nonneg (ℓ x))
  nlinarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftThird
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance thirdDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

theorem differentiableAt_liftSecondJet
    (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    DifferentiableAt ℝ (liftSecondJet ℓ s D DD) x := by
  have h1 := hs.smul_const (ℓ.smulRight ℓ)
  have h2 := ℓ.hasFDerivAt.smul ((crossJetMap ℓ).hasFDerivAt.comp x hD)
  have h3 := (hasFDerivAt_halfSquare ℓ x).smul hDD
  convert! ((h1.add h2).add h3).differentiableAt using 1
  all_goals try with_reducible_and_instances rfl

theorem norm_fderiv_liftSecondJet_le
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      3 * ‖D x‖ + 3 * |ℓ x| * ‖DD x‖ + (ℓ x) ^ 2 / 2 * ‖DDD x‖ := by
  let P := ℓ.smulRight ℓ
  let Q := crossJetMap ℓ
  let T1 := (D x).smulRight P
  let T2 := ℓ x • Q.comp (DD x) + ℓ.smulRight (Q (D x))
  let T3 := ((ℓ x) ^ 2 / 2) • DDD x + (ℓ x • ℓ).smulRight (DD x)
  have h1 : HasFDerivAt (fun y ↦ s y • P) T1 x := hs.smul_const P
  have h2 : HasFDerivAt (fun y ↦ ℓ y • Q (D y)) T2 x := by
    exact ℓ.hasFDerivAt.smul (Q.hasFDerivAt.comp x hD)
  have h3 : HasFDerivAt (fun y ↦ ((ℓ y) ^ 2 / 2) • DD y) T3 x := by
    exact (hasFDerivAt_halfSquare ℓ x).smul hDD
  have hall : HasFDerivAt (liftSecondJet ℓ s D DD) (T1 + T2 + T3) x := by
    convert! (h1.add h2).add h3 using 1
    all_goals try with_reducible_and_instances rfl
  rw [hall.fderiv]
  have hT1 : ‖T1‖ ≤ ‖D x‖ := by
    dsimp only [T1]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (norm_normalTensor_le ℓ hℓ) (norm_nonneg (D x))
  have hQDD : ‖Q.comp (DD x)‖ ≤ 2 * ‖DD x‖ :=
    (ContinuousLinearMap.opNorm_comp_le Q (DD x)).trans
      (mul_le_mul_of_nonneg_right (norm_crossJetMap_le ℓ hℓ) (norm_nonneg (DD x)))
  have hT2 : ‖T2‖ ≤ 2 * |ℓ x| * ‖DD x‖ + 2 * ‖D x‖ := by
    have ht := norm_add_le (ℓ x • Q.comp (DD x)) (ℓ.smulRight (Q (D x)))
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply] at ht
    have ha := mul_le_mul_of_nonneg_left hQDD (abs_nonneg (ℓ x))
    have hb : ‖ℓ‖ * ‖Q (D x)‖ ≤ 2 * ‖D x‖ := by
      calc
        _ ≤ 1 * ‖Q (D x)‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
        _ ≤ 2 * ‖D x‖ := by simpa only [one_mul] using norm_crossJetMap_apply_le ℓ (D x) hℓ
    dsimp only [T2]
    nlinarith
  have hT3 : ‖T3‖ ≤ (ℓ x) ^ 2 / 2 * ‖DDD x‖ + |ℓ x| * ‖DD x‖ := by
    have ht := norm_add_le (((ℓ x) ^ 2 / 2) • DDD x) ((ℓ x • ℓ).smulRight (DD x))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)),
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs] at ht
    have hh := mul_le_mul_of_nonneg_left hℓ (abs_nonneg (ℓ x))
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg (DD x))
    dsimp only [T3]
    nlinarith
  have ht := norm_add_le (T1 + T2) T3
  have ht' := norm_add_le T1 T2
  linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance scaleDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance scaleDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

theorem height_rpow_cancel_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t * t ^ (a - 1) = t ^ a := by
  rw [Real.rpow_sub_one ht.ne']
  field_simp

theorem height_rpow_cancel_two {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t ^ 2 * t ^ (a - 2) = t ^ a := by
  calc
    _ = t ^ (2 : ℝ) * t ^ (a - 2) := by rw [Real.rpow_two]
    _ = t ^ ((2 : ℝ) + (a - 2)) := (Real.rpow_add ht _ _).symm
    _ = t ^ a := by congr 1; ring

theorem liftFirstJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      (C0 + C1 / 2) * |ℓ x| ^ (1 + α) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h0 (abs_nonneg (ℓ x))
  have hb := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp0 : |ℓ x| * |ℓ x| ^ α = |ℓ x| ^ (1 + α) := by
    rw [Real.rpow_add htpos, Real.rpow_one]
  have hp1 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 1) = |ℓ x| ^ (1 + α) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (1 + α) using 1 <;> first | (with_reducible_and_instances rfl) | (congr 1 ; ring_nf)
  have hraw := norm_liftFirstJet_sub_le ℓ hℓ s D x b
  calc
    _ ≤ |ℓ x| * (C0 * |ℓ x| ^ α) + (ℓ x) ^ 2 / 2 * (C1 * |ℓ x| ^ (α - 1)) :=
      hraw.trans (add_le_add ha hb)
    _ = _ := by
      calc
        _ = C0 * (|ℓ x| * |ℓ x| ^ α) + C1 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 1)) := by ring
        _ = _ := by rw [hp0, hp1]; ring

local instance scaleTrilinearNormedGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedSpace_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem liftSecondJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 C2 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      (C0 + 2 * C1 + C2 / 2) * |ℓ x| ^ α := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ℓ x)))
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 := height_rpow_cancel_one htpos α
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 2) = |ℓ x| ^ α := by
    rw [← sq_abs (ℓ x)]
    exact height_rpow_cancel_two htpos α
  calc
    _ ≤ C0 * |ℓ x| ^ α + 2 * |ℓ x| * (C1 * |ℓ x| ^ (α - 1)) +
        (ℓ x) ^ 2 / 2 * (C2 * |ℓ x| ^ (α - 2)) :=
      (norm_liftSecondJet_sub_le ℓ hℓ s D DD x b).trans (add_le_add (add_le_add h0 h1') h2')
    _ = _ := by
      calc
        _ = C0 * |ℓ x| ^ α + 2 * C1 * (|ℓ x| * |ℓ x| ^ (α - 1)) +
            C2 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 2)) := by ring
        _ = _ := by rw [hp1, hp2]; ring

theorem liftSecondJet_derivative_scale_bound (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) {α C1 C2 C3 : ℝ} (ht : ℓ x ≠ 0)
    (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x)
    (hDD : HasFDerivAt DD (DDD x) x)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2))
    (h3 : ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      (3 * C1 + 3 * C2 + C3 / 2) * |ℓ x| ^ (α - 1) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
  have hb := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (ℓ x)))
  have hc := mul_le_mul_of_nonneg_left h3
    (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 : |ℓ x| * |ℓ x| ^ (α - 2) = |ℓ x| ^ (α - 1) := by
    convert height_rpow_cancel_one htpos (α - 1) using 1 <;> first | (with_reducible_and_instances rfl) | (congr 1 ; ring_nf)
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 3) = |ℓ x| ^ (α - 1) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (α - 1) using 1 <;> first | (with_reducible_and_instances rfl) | (congr 1 ; ring_nf)
  calc
    _ ≤ 3 * (C1 * |ℓ x| ^ (α - 1)) +
        3 * |ℓ x| * (C2 * |ℓ x| ^ (α - 2)) +
        (ℓ x) ^ 2 / 2 * (C3 * |ℓ x| ^ (α - 3)) :=
      (norm_fderiv_liftSecondJet_le ℓ hℓ s D DD DDD x hs hD hDD).trans
        (add_le_add (add_le_add ha hb) hc)
    _ = _ := by
      calc
        _ = 3 * C1 * |ℓ x| ^ (α - 1) +
            3 * C2 * (|ℓ x| * |ℓ x| ^ (α - 2)) +
            C3 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 3)) := by ring
        _ = _ := by rw [hp1, hp2]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance assemblyDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance assemblyDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

local instance assemblyTrilinearGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearSpace_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Quantitative data supplied by smoothing a Hölder boundary value at the normal scale. -/
structure BoundaryLiftRegularization (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)

namespace BoundaryLiftRegularization

variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}

def value (a : BoundaryLiftRegularization ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
def first (a : BoundaryLiftRegularization ℓ α) := liftFirstJet ℓ a.s a.D
def second (a : BoundaryLiftRegularization ℓ α) := liftSecondJet ℓ a.s a.D a.DD
def holderConstant (a : BoundaryLiftRegularization ℓ α) : ℝ :=
  (3 * a.C1 + 3 * a.C2 + a.C3 / 2) +
    (a.C0 + 2 * a.C1 + a.C2 / 2) * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + a.H

theorem hasFDerivAt_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (x : E) : HasFDerivAt a.value (a.first x) x := by
  by_cases hx : ℓ x = 0
  · have h := hasFDerivAt_quadraticLift_boundary ℓ hℓ a.s a.nonneg_M a.bounded hx
    change HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * a.s y) (liftFirstJet ℓ a.s a.D x) x
    rw [liftFirstJet_boundary ℓ a.s a.D hx]
    exact h
  · exact hasFDerivAt_quadraticLift ℓ a.s a.D x (a.deriv_s x hx)

theorem first_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.first x - ℓ x • (a.b x • ℓ)‖ ≤ (a.C0 + a.C1 / 2) * |ℓ x| ^ (1 + α) := by
  by_cases hx : ℓ x = 0
  · simp [BoundaryLiftRegularization.first, hx,
      Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  · exact liftFirstJet_scale_error ℓ hℓ a.s a.D x (a.b x) hx
      (a.error x) (a.bound_D x hx)

local instance assemblyTrilinearGroup_rf7df09_2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearSpace_rf7df09_2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem hasFDerivAt_first (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) : HasFDerivAt a.first (a.second x) x := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    have hd := hasFDerivAt_boundary_firstJet ℓ hℓ a.first (fun y ↦ a.b y • ℓ)
      hα (add_nonneg a.nonneg_C0 (div_nonneg a.nonneg_C1 (by norm_num)))
      a.nonneg_H (holder_smul_fixed a.b a.holder ℓ hℓ) (a.first_error hℓ hα) hx
    convert! hd using 1
    all_goals try with_reducible_and_instances rfl
    ext v w
    simp [BoundaryLiftRegularization.second, liftSecondJet_boundary ℓ a.s a.D a.DD hx, hb,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · exact hasFDerivAt_liftFirstJet ℓ a.s a.D a.DD x (a.deriv_s x hx) (a.deriv_D x hx)

theorem second_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.second x - a.b x • ℓ.smulRight ℓ‖ ≤
      (a.C0 + 2 * a.C1 + a.C2 / 2) * |ℓ x| ^ α := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    simp [BoundaryLiftRegularization.second, hb, hx,
      Real.zero_rpow hα.ne']
  · exact liftSecondJet_scale_error ℓ hℓ a.s a.D a.DD x (a.b x) hx
      (a.error x) (a.bound_D x hx) (a.bound_DD x hx)

theorem second_holder (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) (x y : E) :
    ‖a.second x - a.second y‖ ≤ a.holderConstant * ‖x - y‖ ^ α := by
  apply holder_of_boundary_jet_and_derivative ℓ hℓ a.second
    (fun z ↦ a.b z • ℓ.smulRight ℓ) hα hαone
    (add_nonneg (add_nonneg a.nonneg_C0 (mul_nonneg (by norm_num) a.nonneg_C1))
      (div_nonneg a.nonneg_C2 (by norm_num))) a.nonneg_H
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a.nonneg_C1)
      (mul_nonneg (by norm_num) a.nonneg_C2)) (div_nonneg a.nonneg_C3 (by norm_num)))
    (a.second_error hℓ hα)
    (holder_smul_fixed a.b a.holder (ℓ.smulRight ℓ) (norm_normalTensor_le ℓ hℓ))
  · intro z hz
    exact differentiableAt_liftSecondJet ℓ a.s a.D a.DD a.DDD z
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
  · intro z hz
    exact liftSecondJet_derivative_scale_bound ℓ hℓ a.s a.D a.DD a.DDD z hz
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
      (a.bound_D z hz) (a.bound_DD z hz) (a.bound_DDD z hz)

theorem contDiff_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) : ContDiff ℝ 2 a.value := by
  exact contDiff_two_of_derivative_fields a.value a.first a.second
    (a.hasFDerivAt_value hℓ) (a.hasFDerivAt_first hℓ hα)
    (continuous_of_real_holder_bound a.second hα (a.second_holder hℓ hα hαone))

theorem fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1) :
    fderiv ℝ a.value = a.first := funext (fun x ↦ (a.hasFDerivAt_value hℓ x).fderiv)

theorem fderiv_fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) : fderiv ℝ (fderiv ℝ a.value) = a.second := by
  rw [a.fderiv_value hℓ]
  exact funext (fun x ↦ (a.hasFDerivAt_first hℓ hα x).fderiv)

end BoundaryLiftRegularization
end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftPullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local instance pullFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance pullFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance pullEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance pullEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance pullFFGGroup_rf7df09_1 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFGSpace_rf7df09_1 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEGGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEGSpace_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEFGGroup : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEFGSpace : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G) := inferInstance

local instance pullFFFGGroup_rf7df09_1 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGSpace_rf7df09_1 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEEGGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEEGSpace_rf7df09_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
def precomposeJet (L : E →L[ℝ] F) : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E F G).flip L

@[simp] theorem precomposeJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] G) :
    precomposeJet L T = T.comp L := rfl

theorem norm_precomposeJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] G) : ‖precomposeJet L T‖ ≤ ‖T‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le T L).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))

def precomposeSecondJet (L : E →L[ℝ] F) :
    (F →L[ℝ] F →L[ℝ] G) →L[ℝ] (E →L[ℝ] E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (E →L[ℝ] G) (precomposeJet L)).comp
    (precomposeJet L)

@[simp] theorem precomposeSecondJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] G) :
    precomposeSecondJet L T = (precomposeJet L).comp (T.comp L) := rfl

def precomposeThirdJet (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] G := (precomposeSecondJet L).comp (T.comp L)

theorem hasFDerivAt_precomposeFirstJet (L : E →L[ℝ] F)
    (D : F → F →L[ℝ] G) (DD : F → F →L[ℝ] F →L[ℝ] G)
    (x : E) (hD : HasFDerivAt D (DD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeJet L (D (L y))) (precomposeSecondJet L (DD (L x))) x := by
  exact (precomposeJet L).hasFDerivAt.comp x (hD.comp x L.hasFDerivAt)

theorem hasFDerivAt_precomposeSecondJet (L : E →L[ℝ] F)
    (DD : F → F →L[ℝ] F →L[ℝ] G) (DDD : F → F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (x : E) (hDD : HasFDerivAt DD (DDD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeSecondJet L (DD (L y)))
      (precomposeThirdJet L (DDD (L x))) x := by
  exact (precomposeSecondJet L).hasFDerivAt.comp x (hDD.comp x L.hasFDerivAt)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ParametricIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth parameter dependence of a compact integral over a fixed domain.
The integrand need only be smooth on an open neighborhood of the parameterized
compact set, which is essential for the rational physical fiber coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory
open scoped ContDiff Topology

universe u v
variable {E A F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

def partialFirstDerivative (f : E × A → F) (p : E × A) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E A)

omit [ProperSpace E] [CompleteSpace F] in
theorem contDiffOn_partialFirstDerivative {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (partialFirstDerivative f) Ω := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf).2.clm_comp contDiffOn_const

omit [ProperSpace E] [CompleteSpace F] in
theorem hasFDerivAt_first_section {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (x : E) (a : A) (hxa : (x, a) ∈ Ω) :
    HasFDerivAt (fun y => f (y, a)) (partialFirstDerivative f (x, a)) x := by
  have hpair : HasFDerivAt (fun y : E => (y, a)) (ContinuousLinearMap.inl ℝ E A) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E A).hasFDerivAt (x := x)).add_const ((0 : E), a)
  exact ((hf.differentiableOn (by simp) _ hxa).differentiableAt
    (hΩ.mem_nhds hxa)).hasFDerivAt.comp x hpair

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_AffineDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact derivative scaling under an invertible scalar affine map. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f (t • y + z)) x =
      t ^ n • iteratedFDeriv ℝ n f (t • x + z) := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (t • ContinuousLinearMap.id ℝ E) (t⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => by simp [smul_smul, ht]) (fun y => by simp [smul_smul, ht])
  have hi := L.iteratedFDerivWithin_comp_right (fun y => f (y + z))
    uniqueDiffOn_univ (mem_univ (L x)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  change iteratedFDeriv ℝ n ((fun y => f (y + z)) ∘ L) x = _
  rw [hi, iteratedFDeriv_comp_add_right]
  ext v
  change iteratedFDeriv ℝ n f (t • x + z) (fun i => t • v i) =
    (t ^ n) • iteratedFDeriv ℝ n f (t • x + z) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (t • x + z)).map_smul_univ (fun _ => t) v

theorem norm_iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (t • y + z)) x‖ =
      |t| ^ n * ‖iteratedFDeriv ℝ n f (t • x + z)‖ := by
  rw [iteratedFDeriv_affine_scalar f ht z x n, norm_smul, Real.norm_eq_abs, abs_pow]

theorem norm_iteratedFDeriv_sub_const (f : E → F) (c : F) (x : E) {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun y => f y - c) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  congr 2
  funext y
  exact fderiv_sub_const c

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Genuine joint smoothness of moving-scale regularization off scale zero. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

def smoothingParameterSet (m : ℕ) (R : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ≠ 0 ∧ |p.1| + ‖p.2‖ < R}

theorem isOpen_smoothingParameterSet (m : ℕ) (R : ℝ) : IsOpen (smoothingParameterSet m R) :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.abs.add continuous_snd.norm) continuous_const)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_KernelJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Three actual derivatives of a weighted smooth kernel integral. -/

noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Green

universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]

local instance kernelJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance kernelJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance kernelJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

local instance kernelJetFirstComplete_rf7df09_1 : CompleteSpace (E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetSecondComplete_rf7df09_1 : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetThirdComplete_rf7df09_1 : CompleteSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
omit [CompleteSpace F] [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T] [BorelSpace T] in
theorem norm_weighted_integral_le (f : T → F) (w : T → ℝ) {M W : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : ∀ t, |w t| ≤ W) (hM : 0 ≤ M) :
    ‖∫ t, w t • f t ∂μ‖ ≤ μ.real univ * (W * M) := by
  have hb : ∀ᵐ t ∂μ, ‖w t • f t‖ ≤ W * M := by
    filter_upwards with t
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw t) hM)
  have hi := norm_integral_le_of_norm_le (integrable_const (W * M) (μ := μ)) hb
  simpa only [integral_const, smul_eq_mul] using hi

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierUnit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform unit-scale bounds for the first three smoothing derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

local instance unitJetFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondGroup_rf7df09_1 (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierThree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The smoothing estimates in the nested Fréchet-derivative convention. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

local instance smoothingFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondGroup_rf7df09_1 (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "P" => ℝ × E
local instance dataFirstGroup : NormedAddCommGroup (P →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance rawFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftCompact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance compactLiftFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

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

variable {m : ℕ} {α R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance boundedLiftOpen : Fact (IsOpen (univ : Set E)) := ⟨isOpen_univ⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_LocalSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine local third-order boundary estimate. Tangential second-derivative
Schauder estimates and the normal differentiated equation control the entire
third derivative, with an arbitrarily small outer-cutoff error. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Schauder

local instance thirdLocalFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_NormSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary third-order estimate with the actual global third-jet norm
as its small error. The artificial cutoff seminorm has been eliminated. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance thirdNormFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdNormFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ThirdEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The local full third-order estimate at a flattened boundary for the
actual nonlinear Moore equation. All derivative equations and global
Hölder extensions are constructed in `CalculusBoundaryThirdData`. -/

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local instance thirdEstimateFirstGroup : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateFirstSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ThirdReturn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
local instance thirdReturnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnSecondGroup_rf7df09_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FrameDecomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]

def offDiagonal (a : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else a i j

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Change
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact change of variables from the moving physical fiber to a fixed ball. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory

def openFiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ)}

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_SecondGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The second Green identity when the normal quadratic coefficient vanishes. -/

noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology

namespace OAI.Analysis.PDE.Green

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def secondGreenFlux (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ)
    (i : I) (x : E) : ℝ := u x * realFlux d K v i x - v x * realFlux d K u i x

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_TimeBox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A finite time box and one spatial period, in the source's actual physical
coordinates. Its spatial fibers lie in the uniform cutoff box. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory

def physicalTimeBoxLower {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then -L else if (c.symm j).2 = 0 then 0 else -29

def physicalTimeBoxUpper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then L else if (c.symm j).2 = 0 then 1 else 29

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_SmallGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative second Green identity on periodic cells. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory

section NormalFlux
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ) (r u : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ r x (d i) * realFlux d K u i x

end NormalFlux

end OAI.Analysis.PDE.Green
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

/-- The four local quantities in a second-order Schauder estimate.
No derivative identity is encoded here: the periodic application below uses
the actual value, Fréchet derivative, and second Fréchet derivative. -/
def JetBoundOnBall {X F₀ F₁ F₂ : Type*} [MetricSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : X → F₀) (f₁ : X → F₁) (f₂ : X → F₂) (α : ℝ) (x : X) (r M : ℝ) : Prop :=
  ∀ y, dist y x ≤ r → ‖f₀ y‖ ≤ M ∧ ‖f₁ y‖ ≤ M ∧ ‖f₂ y‖ ≤ M ∧
    ∀ z, dist z x ≤ r → ‖f₂ y-f₂ z‖ ≤ M * dist y z ^ α

end OAI.Analysis.PDE.Schauder
end
end


