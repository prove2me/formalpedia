-- Prove2me | Definitions.hex_d4.hex_0a.Def_OAIQ538LSB002
-- name    : OAIQ538LSB002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:10:46.389433+00:00
-- url     : https://prove2.me/theorems/d40ace0a-881e-5ea0-b630-71beab0238db
-- title:
--   Definitions bundle OAIQ538LSB002 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 286 declarations of OpenAI's Lean: 267 definitions, 1 instance and 18 theorems. The definitions and types are `OAI.Analysis.PDE.Dirichlet.fourthCompactFirstGroup`, `OAI.Analysis.PDE.Dirichlet.fourthCompactFirstSpace`, `OAI.Analysis.PDE.Dirichlet.fourthCompactFourthGroup`, `OAI.Analysis.PDE.Dirichlet.fourthCompactFourthSpace`, `OAI.Analysis.PDE.Dirichlet.fourthCompactSecondGroup`, `OAI.Analysis.PDE.Dirichlet.fourthCompactSecondSpace`, `OAI.Analysis.PDE.Dirichlet.fourthCompactThirdGroup`, `OAI.Analysis.PDE.Dirichlet.fourthCompactThirdSpace`, `OAI.Analysis.PDE.Dirichlet.fourthLimitFirstGroup`, `OAI.Analysis.PDE.Dirichlet.fourthLimitFirstSpace`, `OAI.Analysis.PDE.Dirichlet.fourthLimitSecondGroup`, `OAI.Analysis.PDE.Dirichlet.fourthLimitSecondSpace`, `OAI.Analysis.PDE.Dirichlet.fourthLimitThirdGroup`, `OAI.Analysis.PDE.Dirichlet.fourthLimitThirdSpace`, `OAI.Analysis.PDE.Dirichlet.fourthLocal1Group`, `OAI.Analysis.PDE.Dirichlet.fourthLocal1Space`, `OAI.Analysis.PDE.Dirichlet.fourthLocal2Group`, `OAI.Analysis.PDE.Dirichlet.fourthLocal2Space`, `OAI.Analysis.PDE.Dirichlet.fourthLocal3Group`, `OAI.Analysis.PDE.Dirichlet.fourthLocal3Space`, `OAI.Analysis.PDE.Dirichlet.fourthLocal4Group`, `OAI.Analysis.PDE.Dirichlet.fourthLocal4Space`, `OAI.Analysis.PDE.Dirichlet.interiorCutoffSecondGroup`, `OAI.Analysis.PDE.Dirichlet.interiorJetFirstSpace`, `OAI.Analysis.PDE.Dirichlet.interiorPointwiseFirstGroup`, `OAI.Analysis.PDE.Dirichlet.interiorPointwiseFirstSpace`, `OAI.Analysis.PDE.Dirichlet.isometryConjugate`, `OAI.Analysis.PDE.Dirichlet.jetFirstNormedGroup`, `OAI.Analysis.PDE.Dirichlet.jetFirstNormedSpace`, `OAI.Analysis.PDE.Dirichlet.jetSecondNormedGroup`, `OAI.Analysis.PDE.Dirichlet.jetSecondNormedSpace`, `OAI.Analysis.PDE.Dirichlet.jointChartBackground`, `OAI.Analysis.PDE.Dirichlet.jointChartJacobian`, `OAI.Analysis.PDE.Dirichlet.jointChartLoad`, `OAI.Analysis.PDE.Dirichlet.jointChartMapGroup`, `OAI.Analysis.PDE.Dirichlet.linearPullbackCoefficient`, `OAI.Analysis.PDE.Dirichlet.linearizedFirstSpace`, `OAI.Analysis.PDE.Dirichlet.linearizedSecondSpace`, `OAI.Analysis.PDE.Dirichlet.mooreBootstrapFirstGroup`, `OAI.Analysis.PDE.Dirichlet.mooreBootstrapFirstSpace` and 227 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `PDE_Dirichlet_Boundary_Patch`, `PDE_Dirichlet_CalculusJointChartAlgebra`, `PDE_Dirichlet_CalculusJointChartFields`, `PDE_Dirichlet_Fourth_DerivativeLimit`, `PDE_Dirichlet_Fourth_JetCompactness`, `PDE_Dirichlet_InteriorPointwise`, `PDE_Dirichlet_Linear_FluxTransport`, `PDE_Dirichlet_NonlinearParameterJet`, `PDE_Dirichlet_NonlinearParameterJetReindex`, `PDE_Dirichlet_ParameterTangentReindex`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniform`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformCutoff`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformInterior`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformInteriorJets`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformLinear`, `PDE_Dirichlet_Periodic_Chart_SchauderReturnAnalytic`, `PDE_Dirichlet_Periodic_HigherJet`, `PDE_Dirichlet_Periodic_JetAbsorption`, `PDE_Dirichlet_Periodic_SmoothJet`, `PDE_Dirichlet_PointwiseSchauderAbsorption`, `PDE_Dirichlet_RescalePotential`, `PDE_Dirichlet_Rough_Boundary_DifferentiatedEquation`, `PDE_Dirichlet_Rough_Boundary_FourthBootstrap`, `PDE_Dirichlet_Rough_Boundary_MooreBootstrap`, `PDE_Dirichlet_Rough_Boundary_MoorePhysical`, `PDE_Dirichlet_Rough_Boundary_MooreResidual`, `PDE_Dirichlet_Rough_Boundary_NormalJet`, `PDE_Dirichlet_Rough_Boundary_ParameterJets`, `PDE_Dirichlet_Rough_MixedDirectional`, `PDE_Dirichlet_Rough_Moore_SmoothLocal`, `PDE_Dirichlet_Rough_RegularityGlobal`, `PDE_Dirichlet_SchauderIsometryEquation`, `PDE_Dirichlet_ThirdJetCompactness`, `PDE_Dirichlet_Uniform_FourthLocal`, `PDE_Elliptic_Boundary_Chart_DriftSource`, `PDE_Elliptic_Boundary_Chart_Fields`, `PDE_Elliptic_Boundary_CommutatorHolder`, `PDE_Elliptic_Boundary_Curvature`, `PDE_Elliptic_Boundary_DoubleTangentChart`, `PDE_Elliptic_Boundary_Flattening`, `PDE_Elliptic_Boundary_Fourth_ChainRule`, `PDE_Elliptic_Boundary_Fourth_ChartAssembly`, `PDE_Elliptic_Boundary_Fourth_ChartBounds`, `PDE_Elliptic_Boundary_Fourth_ChartJets`, `PDE_Elliptic_Boundary_Fourth_ChartSource`, `PDE_Elliptic_Boundary_Fourth_ComposeTensor`, `PDE_Elliptic_Boundary_Fourth_CompositionHolder`, `PDE_Elliptic_Boundary_Fourth_Coverage`, `PDE_Elliptic_Boundary_Fourth_OperatorRecovery`, `PDE_Elliptic_Boundary_Fourth_Tensor`, `PDE_Elliptic_Boundary_HalfBall`, `PDE_Elliptic_Boundary_HalfPatch`, `PDE_Elliptic_Boundary_HolderActions`, `PDE_Elliptic_Boundary_PullbackEllipticity`, `PDE_Elliptic_Boundary_Quotient`, `PDE_Elliptic_Boundary_Schauder_Drift`, `PDE_Elliptic_Boundary_Schauder_DriftHolder`, `PDE_Elliptic_Boundary_Third_Absorption`, `PDE_Elliptic_Boundary_Third_ComposeTensor`, `PDE_Elliptic_Boundary_Third_Tensor`, `PDE_Elliptic_Boundary_TraceHolder`, `PDE_Elliptic_Boundary_VectorField`, `PDE_Elliptic_Calculus_Boundary_LowerJets`, `PDE_Elliptic_CubeGeometry`, `PDE_Elliptic_DyadicBoxes`, `PDE_Elliptic_Evans_BallExtrema`, `PDE_Elliptic_Evans_CenteredCube`, `PDE_Elliptic_FiniteBasisCover`, `PDE_Elliptic_Gaussian`, `PDE_Elliptic_GaussianBarrier`, `PDE_Elliptic_Scaling`, `PDE_Elliptic_SignedFrame`, `PDE_Schauder_Calculus_Schauder_Coefficient`, `PDE_Schauder_Calculus_Schauder_Perturbation`, `PDE_Variational_CellL2`, `PDE_Variational_Completion`, `PDE_Variational_CompletionIsometry`, `PDE_Variational_FundamentalDomain`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ538LSB006` and `OAIQ538LSB007`; the statements `OAI.Analysis.PDE.Elliptic.exists_composed_third_holder`, `OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_tangential_thirds` and `OAI.Analysis.PDE.Elliptic.fourth_fderiv_comp`; the proofs of `OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_tangential_thirds`, `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_third_holder`, `OAI.Analysis.PDE.Elliptic.fourth_fderiv_comp` and `OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields`.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory at commit 3344da5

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

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Patch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine local sublevel patch, including its artificial spherical boundary. -/
def sublevelPatch (r : E → ℝ) (R : ℝ) : Set E :=
  {x | r x ≤ 0} ∩ closedBall 0 R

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

def flatteningMap (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w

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

def pullbackEllipticOperator (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CalculusJointChartAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

local instance jointChartMapGroup (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CalculusJointChartFields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {V E X Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Pullback of an inverse Jacobian to a fixed spatial chart. -/
def jointChartJacobian (P : E → X) (G : X → E) (J : Z × E → V →L[ℝ] E)
    (q : Z × X) : V →L[ℝ] X :=
  (fderiv ℝ P (G q.2)).comp (J (q.1,G q.2))

def jointChartBackground (G : X → E) (Bg : Z × E → V →L[ℝ] V →L[ℝ] ℝ)
    (q : Z × X) : V →L[ℝ] V →L[ℝ] ℝ := Bg (q.1,G q.2)

def jointChartLoad (G : X → E) (load : Z × E → ℝ) (q : Z × X) : ℝ :=
  load (q.1,G q.2)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_DerivativeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local instance fourthLimitFirstGroup : NormedAddCommGroup (E →L[ℝ] Y) := inferInstance
local instance fourthLimitFirstSpace : NormedSpace ℝ (E →L[ℝ] Y) := inferInstance
local instance fourthLimitSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Scaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def rescalePoint (z : E) (r : ℝ) (x : E) : E := z + r • x

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Gaussian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def radialGaussian (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_GaussianBarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def gaussianBarrier (a R : ℝ) (x : E) : ℝ := Real.exp (-a * R ^ 2) - radialGaussian a x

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

def closedHalfBall (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DyadicBoxes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*}

/-- A dyadic descendant is specified by its successive half-box choices. -/
def dyadicBox (B : Box ι) : List (Set ι) → Box ι
  | [] => B
  | s :: w => dyadicBox (B.splitCenterBox s) w

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CubeGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def euclideanBox (B : Box ι) : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' (B : Set (ι → ℝ))

def cubeCenter (B : Box ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_BallExtrema
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [MetricSpace E] [ProperSpace E]

def ballUpper (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sSup (w '' closedBall z r)

def ballLower (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sInf (w '' closedBall z r)

def familyOscillation {J : Type*} [Fintype J] (w : J → E → ℝ) (z : E) (r : ℝ) : ℝ :=
  ∑ j, (ballUpper (w j) z r - ballLower (w j) z r)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_CenteredCube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def centeredCube (z : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 < r) : Box ι where
  lower i := z i - r
  upper i := z i + r
  lower_lt_upper i := by linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Quotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def boundaryQuotientSet (v : E) (u : E → ℝ) (r : ℝ) : Set ℝ :=
  (fun x => u x / inner ℝ v x) '' {x | ‖x‖ ≤ r ∧ 0 < inner ℝ v x}

def boundarySlopeInf (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sInf (boundaryQuotientSet v u r)
def boundarySlopeSup (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sSup (boundaryQuotientSet v u r)
def boundarySlopeOsc (v : E) (u : E → ℝ) (r : ℝ) : ℝ :=
  boundarySlopeSup v u r - boundarySlopeInf v u r

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_JetCompactness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance fourthCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

def chartCurvature (u : E → ℝ) (G : E → E) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient (fun y => fderiv ℝ u (G z) (G y))) z

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Fields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate tangent fields are pushed forward by the genuine boundary chart.
Their differentiated scalar fields are exactly mixed derivatives in flat coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def chartTangentField (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e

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

/-- The vector obtained by applying a nondivergence operator to a chart.
It depends on the coefficient values and the second chart derivatives,
never on derivatives of the coefficient. -/
def chartDrift (A : E → E →L[ℝ] E) (P : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ P) x (A x (stdOrthonormalBasis ℝ E i))
    (stdOrthonormalBasis ℝ E i)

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

local instance driftHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance driftHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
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

def nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A supported Hölder coefficient field acts on the actual Hessian. -/

noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

abbrev EuclideanHessian (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ

instance instEuclideanHessianNormedGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))

end OAI.Analysis.PDE.Schauder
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

local instance uniformLinearFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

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

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance interiorJetFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance interiorCutoffSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance interiorPointwiseFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CellL2
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem norm_sq_toLp_eq_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Completion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Completion of actual test gradients.  The scalar-value map is constructed
by extending the Poincaré-controlled test-value map. -/

open Set
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {T H Y : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

abbrev GradientCompletion (g : T →ₗ[ℝ] H) := ↥g.range.topologicalClosure

def testGradient (g : T →ₗ[ℝ] H) : T →ₗ[ℝ] GradientCompletion g :=
  g.codRestrict g.range.topologicalClosure
    (fun t ↦ g.range.le_topologicalClosure (LinearMap.mem_range_self g t))

@[simp] theorem coe_testGradient (g : T →ₗ[ℝ] H) (t : T) :
    (testGradient g t : H) = g t := rfl

theorem denseRange_testGradient (g : T →ₗ[ℝ] H) : DenseRange (testGradient g) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hx : (x : H) ∈ closure (Set.range g) := x.property
  obtain ⟨y, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨t, ht⟩

def completedValue (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y) :
    GradientCompletion g →L[ℝ] Y := v.extendOfNorm (testGradient g)

theorem completedValue_testGradient (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (t : T) :
    completedValue g v (testGradient g t) = v t :=
  LinearMap.extendOfNorm_eq (denseRange_testGradient g) ⟨C, hC⟩ t

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Linear_FluxTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section LinearCoordinates
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Contravariant coefficient pullback. The adjoint on the right accounts
for the gradient, while the inverse on the left accounts for the flux. -/
def linearPullbackCoefficient (L : E ≃L[ℝ] F) (A : F → F →L[ℝ] F) (x : E) : E →L[ℝ] E :=
  L.symm.toContinuousLinearMap.comp
    ((A (L x)).comp L.symm.toContinuousLinearMap.adjoint)

end LinearCoordinates

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ParameterJets
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance parameterJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance parameterJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_NormalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalJetRemainder (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x - (fderiv ℝ (fderiv ℝ f) x ν ν) • ℓ.smulRight ℓ

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_DifferentiatedEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance linearizedFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance linearizedFirstGroup_r292eaf_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance linearizedSecondGroup_r292eaf_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NonlinearParameterJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

attribute [local instance] linearizedFirstSpace
  linearizedSecondSpace

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def spatialGradientRestriction (i : E →L[ℝ] W) :
    (W →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E W ℝ).flip i

@[simp] theorem spatialGradientRestriction_apply (i : E →L[ℝ] W)
    (a : W →L[ℝ] ℝ) (v : E) : spatialGradientRestriction i a v = a (i v) := rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NonlinearParameterJetReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact reindexing of a parameter-dependent nonlinear equation and its normal symbol. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

attribute [local instance] linearizedFirstSpace
  linearizedSecondSpace

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def reindexParameterProjection (e : W ≃L[ℝ] Z × E) : W →L[ℝ] Z :=
  (ContinuousLinearMap.fst ℝ Z E).comp e.toContinuousLinearMap

def reindexSpatialProjection (e : W ≃L[ℝ] Z × E) : W →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ Z E).comp e.toContinuousLinearMap

def reindexSpatialInclusion (e : W ≃L[ℝ] Z × E) : E →L[ℝ] W :=
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Z E)

@[simp] theorem reindexParameterProjection_apply (e : W ≃L[ℝ] Z × E) (w : W) :
    reindexParameterProjection e w = (e w).1 := rfl

@[simp] theorem reindexSpatialProjection_apply (e : W ≃L[ℝ] Z × E) (w : W) :
    reindexSpatialProjection e w = (e w).2 := rfl

@[simp] theorem reindexSpatialInclusion_apply (e : W ≃L[ℝ] Z × E) (v : E) :
    e (reindexSpatialInclusion e v) = (0,v) := by
  exact e.apply_symm_apply (0,v)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ParameterTangentReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The tangent space of a spatial halfspace in the enlarged ambient space
is exactly the product of all parameter directions and the spatial
tangent space. -/
def reindexTangentEquiv (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) :
    (k.comp (reindexSpatialProjection e)).ker ≃L[ℝ] Z × k.ker where
  toFun u := ((e u).1,⟨(e u).2,u.property⟩)
  invFun u := ⟨e.symm (u.1,(u.2:E)),by
    change k ((e (e.symm (u.1,(u.2:E)))).2) = 0
    rw [e.apply_symm_apply]
    exact u.2.property⟩
  left_inv u := by
    apply Subtype.ext
    exact e.symm_apply_apply u
  right_inv u := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (e.apply_symm_apply (u.1,(u.2:E)))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (e.apply_symm_apply (u.1,(u.2:E)))
  map_add' u v := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (map_add e (u:W) (v:W))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (map_add e (u:W) (v:W))
  map_smul' a u := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (map_smul e a (u:W))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (map_smul e a (u:W))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem reindexTangentEquiv_fst
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    (reindexTangentEquiv e k v).1 = (e v).1 := rfl

@[simp] theorem reindexTangentEquiv_snd
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    ((reindexTangentEquiv e k v).2:E) = (e v).2 := rfl

end OAI.Analysis.PDE.Dirichlet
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

local instance uniformCutoffFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance uniformCutoffFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance uniformCutoffSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance uniformChartFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance uniformChartFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_SchauderReturnAnalytic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance returnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance returnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance returnSecondGroup_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance returnSecondSpace_r292eaf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_HigherJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

local instance periodicThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_JetAbsorption
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance periodicAbsorbFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance periodicAbsorbFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance periodicAbsorbSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance jetFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance jetFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance jetSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance jetSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PointwiseSchauderAbsorption
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance pointwiseAbsorbFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance pointwiseAbsorbFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance pointwiseAbsorbSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RescalePotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def rescalePotential (f : E → ℝ) (z : E) (R : ℝ) (x : E) : ℝ :=
  (R ^ 2)⁻¹ • f (OAI.Analysis.PDE.Elliptic.rescalePoint z R x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_FourthBootstrap
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance roughFourthBootstrapFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance roughFourthBootstrapFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance roughFourthBootstrapSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance roughFourthBootstrapSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_MooreResidual
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance residualFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance residualFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance residualSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance residualSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_MooreBootstrap
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

variable {m n : ℕ}

local instance mooreBootstrapFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance mooreBootstrapFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance mooreBootstrapSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance mooreBootstrapSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_MoorePhysical
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

variable {m n : ℕ}

local instance physicalBootstrapFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance physicalBootstrapFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance physicalBootstrapSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance physicalBootstrapSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_MixedDirectional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The tensor slots for successive directional differentiation are in
reverse list order: the first differentiating direction is the last slot. -/
def reverseDirections : (vs : List E) → Fin vs.length → E
  | [] => Fin.elim0
  | v :: vs => Fin.snoc (reverseDirections vs) v

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_SmoothLocal
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

variable {m n : ℕ}

local instance smoothLocalFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance smoothLocalFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance smoothLocalSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance smoothLocalSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CompletionIsometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {T H K : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

def completionMap (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K) :
    GradientCompletion g →L[ℝ] GradientCompletion h :=
  completedValue g (testGradient h)

omit [CompleteSpace H] in
theorem completionMap_test (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖≤‖g t‖) (t : T) :
    completionMap g h (testGradient g t) = testGradient h t := by
  apply completedValue_testGradient (C := 1)
  intro t
  change ‖h t‖≤1*‖g t‖
  simpa only [one_mul] using hnorm t

omit [CompleteSpace H] in
theorem completionMap_norm (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (u : GradientCompletion g) :
    ‖completionMap g h u‖=‖u‖ := by
  have heq := (denseRange_testGradient g).equalizer
    ((completionMap g h).continuous.norm) continuous_norm
    (funext fun t ↦ by
      rw [Function.comp_apply, completionMap_test g h (fun t ↦ (hnorm t).le)]
      exact hnorm t)
  exact congrFun heq u

theorem completionMap_inverse (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (u : GradientCompletion g) :
    completionMap h g (completionMap g h u)=u := by
  have heq := (denseRange_testGradient g).equalizer
    ((completionMap h g).continuous.comp (completionMap g h).continuous) continuous_id
    (funext fun t ↦ by
      simp only [Function.comp_apply, completionMap_test g h (fun t ↦ (hnorm t).le),
        completionMap_test h g (fun t ↦ (hnorm t).ge), id_eq])
  exact congrFun heq u

def completionIsometry (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) : GradientCompletion g ≃ₗᵢ[ℝ] GradientCompletion h where
  toLinearEquiv :=
    { (completionMap g h).toLinearMap with
      invFun := completionMap h g
      left_inv := completionMap_inverse g h hnorm
      right_inv := completionMap_inverse h g (fun t ↦ (hnorm t).symm) }
  norm_map' := completionMap_norm g h hnorm

@[simp] theorem completionIsometry_test (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (t : T) :
    completionIsometry g h hnorm (testGradient g t)=testGradient h t :=
  completionMap_test g h (fun t ↦ (hnorm t).le) t

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_FundamentalDomain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped Pointwise
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem unique_integer_shift (a x L : ℝ) (hL : 0<L) :
    ∃! k : ℤ, a ≤ (k:ℝ)*L+x ∧ (k:ℝ)*L+x < a+L := by
  refine ⟨-⌊(x-a)/L⌋, ?_, ?_⟩
  · have h₀ := Int.floor_le ((x-a)/L)
    have h₁ := Int.lt_floor_add_one ((x-a)/L)
    have heq : (x-a)/L*L = x-a := div_mul_cancel₀ _ hL.ne'
    have h₂ := mul_le_mul_of_nonneg_right h₀ hL.le
    have h₃ := mul_lt_mul_of_pos_right h₁ hL
    simp only [Int.cast_neg]
    constructor <;> nlinarith
  · intro k hk
    have heq : (x-a)/L*L = x-a := div_mul_cancel₀ _ hL.ne'
    have hf : ⌊(x-a)/L⌋ = -k := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_neg]
      constructor
      · apply (mul_le_mul_iff_left₀ hL).mp
        nlinarith [hk.1]
      · apply (mul_lt_mul_iff_left₀ hL).mp
        nlinarith [hk.2]
    omega

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_RegularityGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

section Jets
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance roughGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance roughGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance roughGlobalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance roughGlobalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

end Jets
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

/-- Contravariant transport of a coefficient by a constant isometry. -/
def isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) : E →L[ℝ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem isometryConjugate_apply (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v : E) :
    isometryConjugate e A v = e.symm (A (e v)) := rfl

@[simp] theorem isometryConjugate_symm (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    isometryConjugate e.symm (isometryConjugate e A) = A := by
  ext v
  simp only [isometryConjugate_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem isometryConjugate_sub (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    isometryConjugate e (A - B) = isometryConjugate e A - isometryConjugate e B := by
  ext v
  simp only [isometryConjugate_apply, sub_apply, map_sub]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ThirdJetCompactness
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance thirdCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.PDE.Dirichlet

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
local instance fourthTensorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Uniform_FourthLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E P V ι A : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance fourthLocal1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_VectorField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact differentiation by a variable vector field.  Unlike a rigid-motion
commutator, this retains the curvature terms needed for a boundary chart. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter
open scoped Topology

section Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The chart commutator only uses two derivatives of the solution. -/
def fieldCommutator (A : E → E →L[ℝ] E) (f : E → ℝ) (T : E → E) (x : E) : ℝ :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    fderiv ℝ (fderiv ℝ f) x (A x b) (fderiv ℝ T x b) +
    fderiv ℝ (fderiv ℝ f) x b (fderiv ℝ T x (A x b)) +
    fderiv ℝ f x (fderiv ℝ (fderiv ℝ T) x (A x b) b)

end Elliptic

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Hölder bounds for the lower-order commutator. The coefficient
and solution enter only through their existing C^α first and second jets. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

section Commutator

local instance commutatorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance commutatorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance commutatorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance commutatorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance commutatorFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance commutatorFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance commutatorFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance commutatorFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end Commutator
end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_DriftSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The drift in a differentiated curved-chart equation is controlled by
the original C²,α jets. It does not cost a third derivative. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

local instance chartDriftSourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_DoubleTangentChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance doubleTangent1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance doubleTangent1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance doubleTangent2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleTangent2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChainRule
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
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

local instance fourthChainFFirstGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance fourthChainFFirstSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance fourthChainFSecondGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFSecondSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFThirdGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFThirdSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainGFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance fourthChainGFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance fourthChainGSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainCFirstGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance fourthChainCFirstSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance fourthChainCSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance

/-- The fifteen terms in the fourth-order chain rule. -/
def fourthChainValue
    (f1 : F →L[ℝ] G)
    (f2 : F →L[ℝ] F →L[ℝ] G)
    (f3 : F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (f4 : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (g1 : E →L[ℝ] F)
    (g2 : E →L[ℝ] E →L[ℝ] F)
    (g3 : E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (g4 : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (q v w z : E) : G :=
      f4 (g1 q) (g1 v) (g1 w) (g1 z) +
      f3 (g2 q v) (g1 w) (g1 z) +
      f3 (g1 v) (g2 q w) (g1 z) +
      f3 (g1 v) (g1 w) (g2 q z) +
      f3 (g1 q) (g2 v w) (g1 z) +
      f2 (g3 q v w) (g1 z) +
      f2 (g2 v w) (g2 q z) +
      f3 (g1 q) (g1 w) (g2 v z) +
      f2 (g2 q w) (g2 v z) +
      f2 (g1 w) (g3 q v z) +
      f3 (g1 q) (g1 v) (g2 w z) +
      f2 (g2 q v) (g2 w z) +
      f2 (g1 v) (g3 q w z) +
      f2 (g1 q) (g3 v w z) +
      f1 (g4 q v w z)

end OAI.Analysis.PDE.Elliptic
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

open OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance boundaryThirdTensorFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance boundaryThirdTensorFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance boundaryThirdTensorSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance boundaryThirdTensorSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_OperatorRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance fourthOperator1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthOperator2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthOperator1Group_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthOperatorEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthOperatorEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HolderActions
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

local instance actionsFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance actionsFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance actionsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance fourthSource1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthSource1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local instance fourthAssembly1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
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

local instance fourthFixed1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance fourthBound1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthBound1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthBound2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_CompositionHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

local instance fourthComposeScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar4Group_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeField1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthComposeScalar4Space_r292eaf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeField1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthComposeField2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance


end OAI.Analysis.PDE.Elliptic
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

local instance fourthComposeTensor1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance


local instance fourthComposeTensor1Space_r292eaf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor2Group_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor2Space_r292eaf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor3Group_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor3Space_r292eaf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor4Group_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeMap1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthComposeTensor4Space_r292eaf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeMap1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthComposeMap2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance


end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_ComposeTensor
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

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

local instance composeTensorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance composeTensorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance composeTensorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance composeTensorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance composeTensorThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance composeTensorThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance composeTensorFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance composeTensorFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance composeTensorFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance composeTensorFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance composeTensorFieldThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance composeTensorFieldThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Coverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance fourthCover1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthCover1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthCover2Group_r292eaf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCover2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}

def closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_LowerJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local instance lowerJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance lowerJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_TraceHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The prescribed boundary extension contributes an explicit controlled
Hölder source when subtracted from a differentiated chart equation. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

local instance boundaryTraceHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance boundaryTraceHolderEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Absorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Returning the nonlinear boundary estimate to physical coordinates.
The physical radius is fixed before the absorption parameter, and every
constant is fixed before the solution. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

local instance boundGenericFirstGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance boundGenericFirstSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance boundGenericSecondGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericSecondSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericThirdGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericThirdSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

def ThirdDerivativeBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (S : Set F) (α M : ℝ) : Prop :=
  (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ M) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M*‖x-y‖^α)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FiniteBasisCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : Set (E →L[ℝ] E) :=
  {A | ∀ i j, i ≠ j → |inner ℝ (b i) (A (b j))| < eps}

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_SignedFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]

abbrev SignedFrameIndex (I : Type*) := I ⊕ ((I × I) ⊕ (I × I))

end OAI.Analysis.PDE.Elliptic
end
end


