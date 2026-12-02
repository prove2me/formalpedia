-- Prove2me | Definitions.hex_91.hex_82.Def_OAIQ538LSB008
-- name    : OAIQ538LSB008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:26:07.05324+00:00
-- url     : https://prove2.me/theorems/9182a3ec-f5b0-58fb-8d8d-a7fd11de2f7d
-- title:
--   Definitions bundle OAIQ538LSB008 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 70 declarations of OpenAI's Lean: 68 definitions, 1 inductive type or structure and 1 instance. The definitions and types are `OAI.Analysis.PDE.Dirichlet.IsRoughPathPoint`, `OAI.Analysis.PDE.Dirichlet.MooreDirichletSchauderSupEstimate`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.mixedParamHolderGroup`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.mixedParamHolderSpace`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTC2Group`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTC2Space`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterRegularityHolderGroup`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterRegularityHolderSpace`, `OAI.Analysis.PDE.Dirichlet.PositiveInvertibleMooreNeighborhood`, `OAI.Analysis.PDE.Dirichlet.SecondSourceData`, `OAI.Analysis.PDE.Dirichlet.SecondSourceData.Bounded`, `OAI.Analysis.PDE.Dirichlet.SecondSourceData.Realizes`, `OAI.Analysis.PDE.Dirichlet.SecondSourceData.jet`, `OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.initial`, `OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate`, `OAI.Analysis.PDE.Dirichlet.UniformPathMooreSolvability`, `OAI.Analysis.PDE.Dirichlet.UniformPeriodicMooreSchauderEstimate`, `OAI.Analysis.PDE.Dirichlet.UniformRestrictedInverseBound`, `OAI.Analysis.PDE.Dirichlet.adaptedRotation`, `OAI.Analysis.PDE.Dirichlet.adaptedTangent`, `OAI.Analysis.PDE.Dirichlet.bgFirstGroup`, `OAI.Analysis.PDE.Dirichlet.bgFirstSpace`, `OAI.Analysis.PDE.Dirichlet.bgSecondGroup`, `OAI.Analysis.PDE.Dirichlet.bgSecondSpace`, `OAI.Analysis.PDE.Dirichlet.boundaryFieldFactor`, `OAI.Analysis.PDE.Dirichlet.boundaryFieldLinear`, `OAI.Analysis.PDE.Dirichlet.boundaryFieldTranslation`, `OAI.Analysis.PDE.Dirichlet.boundaryRotation`, `OAI.Analysis.PDE.Dirichlet.closedC2NormedGroup`, `OAI.Analysis.PDE.Dirichlet.closedC2NormedSpace`, `OAI.Analysis.PDE.Dirichlet.closedExtractionHolderGroup`, `OAI.Analysis.PDE.Dirichlet.closedExtractionHolderSpace`, `OAI.Analysis.PDE.Dirichlet.coefficientJetDerivativeGroup`, `OAI.Analysis.PDE.Dirichlet.coefficientJetDerivativeSpace`, `OAI.Analysis.PDE.Dirichlet.continuityInverseC2Group`, `OAI.Analysis.PDE.Dirichlet.continuityInverseC2Space`, `OAI.Analysis.PDE.Dirichlet.curveTangentsHolderGroup`, `OAI.Analysis.PDE.Dirichlet.curveTangentsHolderSpace`, `OAI.Analysis.PDE.Dirichlet.derivativeC2NormedGroup`, `OAI.Analysis.PDE.Dirichlet.derivativeC2NormedSpace` and 29 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `PDE_Dirichlet_AdaptedContinuous`, `PDE_Dirichlet_Boundary_Continuity_Inverse`, `PDE_Dirichlet_Boundary_Continuity_Step`, `PDE_Dirichlet_Boundary_Fields`, `PDE_Dirichlet_Boundary_InverseOperator`, `PDE_Dirichlet_Boundary_UniformClassical`, `PDE_Dirichlet_Boundary_UniformDirichlet`, `PDE_Dirichlet_Boundary_UniformInverse`, `PDE_Dirichlet_C2HolderNonlinear`, `PDE_Dirichlet_C2HolderPeriodicDerivative`, `PDE_Dirichlet_C2HolderPeriodicDerivativeValue`, `PDE_Dirichlet_C2HolderPeriodicSmooth`, `PDE_Dirichlet_Fourth_BackgroundBound`, `PDE_Dirichlet_Fourth_CoefficientJet`, `PDE_Dirichlet_Fourth_PathBackground`, `PDE_Dirichlet_Fourth_PathSource`, `PDE_Dirichlet_Fourth_SourceBound`, `PDE_Dirichlet_Fourth_SourceUniform`, `PDE_Dirichlet_InitialSolution`, `PDE_Dirichlet_Periodic_DerivativeInjective`, `PDE_Dirichlet_RealOperator`, `PDE_Dirichlet_Rough_Boundary_ClosedExtraction`, `PDE_Dirichlet_Rough_Boundary_CurveTangents`, `PDE_Dirichlet_Rough_Boundary_ParameterJets`, `PDE_Dirichlet_Rough_GeometricIFT`, `PDE_Dirichlet_Rough_InteriorRegularity`, `PDE_Dirichlet_Rough_Moore`, `PDE_Dirichlet_Rough_Moore_C4Regularity`, `PDE_Dirichlet_Rough_Moore_DerivativeShift`, `PDE_Dirichlet_Rough_Moore_Inverse`, `PDE_Dirichlet_Rough_Moore_Schauder`, `PDE_Dirichlet_Rough_Moore_SmoothData`, `PDE_Dirichlet_Rough_Parameter_IFT`, `PDE_Dirichlet_Rough_Parameter_JetExtraction`, `PDE_Dirichlet_Rough_Parameter_Regularity`, `PDE_Schauder_Calculus_Schauder_BanachData`.
--
--   **Imports.** It imports the bundles `OAIQ538LSB005` and `OAIQ538LSB006` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ538LSB011`; the statements `OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit.lower_operator_limit`, `OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_restricted_inverse_bound`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.hasGeometricSolutionFamilies_of_invertible`, `OAI.Analysis.PDE.Dirichlet.SecondSourceData.jet_actual`, `OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.rough_continuation`, `OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_second_source_bound`, `OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder`, `OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_shift`, `OAI.Analysis.PDE.Dirichlet.hasGeometricSolutionCurves_of_invertible`, `OAI.Analysis.PDE.Dirichlet.mooreDirichletSolvable_of_uniform_schauder`, `OAI.Analysis.PDE.Dirichlet.uniform_periodic_moore_schauder`, `OAI.Analysis.PDE.Elliptic.closed_hessian_holder_on_compact` and `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate`; the proofs of `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.nonempty_physicalPacketSolution_of_local_smooth`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.exists_positive_parameter_family`, `OAI.Analysis.Fourier.WavePackets.positive_packet_solvability`, `OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit.lower_operator_limit`, `OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_restricted_inverse_bound`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.hasGeometricSolutionFamilies_of_invertible`, `OAI.Analysis.PDE.Dirichlet.SecondSourceData.jet_actual`, `OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.rough_continuation`, `OAI.Analysis.PDE.Dirichlet.exists_C3_moore_dirichlet_solution_unconditional`, `OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_second_source_bound`, `OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder`, `OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_shift`, `OAI.Analysis.PDE.Dirichlet.hasGeometricSolutionCurves_of_invertible`, `OAI.Analysis.PDE.Dirichlet.mooreDirichletSolvable_of_uniform_schauder`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_fourth_holder`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_remainder_double_field_bounds`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_background_forcing_half`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate`, `OAI.Analysis.PDE.Schauder.ParameterJetFields.partial_fderiv_base_isInvertible` and `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.partial_fderiv_zero_isInvertible`.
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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AdaptedContinuous
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Topology InnerProductSpace Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

def adaptedTangent {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • realTangentProjection (covectorNormal g)
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e))

def adaptedRotation {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  rigidMotionMatrix (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
    (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderNonlinear
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}

local instance nonlinearC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

local instance periodicC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance periodicC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RealOperator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

def logOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ • (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)

/-- The actual symmetric real coefficient operator of log det H. -/
def logRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (logOperatorFunctional A)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_BanachData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The closed Banach space of Hölder data supported in a fixed ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

instance instGlobalC2HolderNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_Schauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance roughSupFirstGroup_r9649bf_1 : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupFirstSpace_r9649bf_1 : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondGroup_r9649bf_1 : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondSpace_r9649bf_1 : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
/-- The a priori Schauder estimate for genuine global C³ representatives,
still retaining the C⁰ term. This does not assert solvability of any equation,
and does not require an extension theorem for arbitrary rough Hölder jets. -/
def MooreDirichletSchauderSupEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ F : CoordinateSpace n 4 → ℝ,
    (∀ x : D, |F x| ≤ B) →
    (∀ x y : D, |F x - F y| ≤ B * dist x y ^ α) →
    ∀ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u → LatticePeriodic e lat u →
      (∀ x, x ∈ D → x ∉ Ω → u x = 0) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) →
      ‖v‖ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Uniform global Schauder estimates, stated only for the actual Moore
coefficients. No inverse, solvability, or compactness is included in this premise. -/
def UniformPeriodicMooreSchauderEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) : Prop :=
  ∀ lam M : ℝ, 0 < lam → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ ψ : CoordinateSpace n 4 → ℝ, ContDiff ℝ ∞ ψ → LatticePeriodic e lat ψ →
    (∀ x ∈ D, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
    (∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v)) →
    (∀ x ∈ D, ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ ≤ M) →
    (∀ x ∈ D, ∀ y ∈ D,
      ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) -
        detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)‖ ≤ M * dist x y ^ α) →
    MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) C

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicDerivativeValue
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}

local instance closedC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicDerivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

local instance derivativeC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_DerivativeInjective
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance injectiveC2NormedGroup {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance inverseC2NormedGroup {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Dirichlet.continuityInverseFirstGroup
local instance continuityInverseFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityInverseSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityInverseSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityInverseC2Group {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityInverseC2Space {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

local instance continuityInverseC2Module_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityInverseC2Bounded_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance continuityInverseC2Continuous_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
def PositiveInvertibleMooreNeighborhood
    {Ω D : Set E} {hΩD : Ω ⊆ D} {α : ℝ}
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hvp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  let F := periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  ∀ᶠ f in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
    (∀ x : D, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+w.val)) x)).PosDef) ∧
    F w = f ∧ (fderiv ℝ F w).IsInvertible

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Step
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

local instance continuityStepFirstGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance continuityStepFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityStepSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityStepSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.continuityStepC2Group
local instance continuityStepC2Space_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityStepC2Module_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
def IsRoughPathPoint
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hrp : LatticePeriodic e lat r) (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hBp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (F₀ F₁ : E → ℝ) (t : ℝ)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  (∀ x : {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x)).PosDef) ∧
  (∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x) = densityPath F₀ F₁ t x) ∧
  (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
    (hrp.comp (fun t => t < 0)) (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Fields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def boundaryRotation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  adaptedRotation (fderiv ℝ r x) (fderiv ℝ (fderiv ℝ r) x) e

def boundaryFieldLinear {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  realMatrixAction (realRepresentation (boundaryRotation r x e))

def boundaryFieldTranslation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  e - boundaryFieldLinear r x e x

def boundaryFieldFactor {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (covectorNormal (fderiv ℝ r x)) e / ‖fderiv ℝ r x‖

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_InverseOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Dirichlet.inverseOperatorFirstGroup
local instance inverseOperatorFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.inverseOperatorC2Group
local instance inverseOperatorC2Space {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_UniformInverse
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace (n+1) 4
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformInverseFirstGroup
local instance uniformInverseFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance uniformInverseSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformInverseSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformInverseC2Group {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

local instance uniformInverseC2Space_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance uniformInverseC2Module_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance uniformInverseC2Bounded_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance uniformInverseC2Continuous_r9649bf_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
def pathMooreLinearization
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := d.exponent/2) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ (d.exponent/2) :=
  restrictedMooreDerivative hΩK (div_nonneg d.exponent_pos.le (by norm_num)) e lat
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s))

def UniformRestrictedInverseBound
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
      (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := d.exponent/2) e lat),
      ‖u‖ ≤ C * ‖restrictedMooreDerivative hΩK (div_nonneg d.exponent_pos.le (by norm_num)) e lat
        (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) u‖

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_UniformDirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace (n+1) 4

local instance uniformDirichletFirstGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance uniformDirichletFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance uniformDirichletSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformDirichletSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def UniformPathMooreSolvability
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat),
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x : {x | r x ≤ 0},
        OAI.LinearAlgebra.Moore.mooreDifferential (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK (d.exponent/2) OAI.Analysis.Calculus.Quaternion.fourSlots U) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_UniformClassical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace (n+1) 4

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformClassicalFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformClassicalFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformClassicalSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformClassicalSecondSpace
def UniformPathClassicalEstimate
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (w : E → ℝ), ContDiff ℝ 2 w → LatticePeriodic e lat w →
    (∀ x, r x = 0 → w x = 0) →
    (∀ x (hx : r x < 0),
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y)) w x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val ⟨x,hΩK hx⟩) →
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_CoefficientJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore cofactor and its spatial derivative as smooth functions
of the second and third jets, with uniform Hölder bounds on bounded jet sets. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ}
local notation "E" => CoordinateSpace n 4
local notation "H2" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "H3" => (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetThirdSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixSpace
local instance coefficientJetDerivativeGroup :
    NormedAddCommGroup (H2 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (H2 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance coefficientJetDerivativeSpace :
    NormedSpace ℝ (H2 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (H2 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))

def mooreCoefficientDerivativeJetMap (q : H2 × H3) :
    E →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  (fderiv ℝ mooreCoefficientJetMap q.1).comp q.2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_BackgroundBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local notation "E" => CoordinateSpace n 4
local notation "H2" => (E →L[ℝ] E →L[ℝ] ℝ)
local instance bgFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance bgFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance bgSecondGroup : NormedAddCommGroup H2 := inferInstance
local instance bgSecondSpace : NormedSpace ℝ H2 := inferInstance

def mooreTraceJetExpression (p : H2 × H2) : ℝ :=
  ∑ i : Fin n × Fin 4, ∑ j : Fin n × Fin 4,
    mooreCoefficientJetMap p.1 i j * p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform bounds for the twice-tangential source from bounded lower jets. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundRestGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundRestSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFullGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFullSpace
local instance sourceBoundScalar1Proper_r9649bf_1 : ProperSpace (E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Proper_r9649bf_1 : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Proper_r9649bf_1 : ProperSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundVector1Proper_r9649bf_1 : ProperSpace (E →L[ℝ] E) := inferInstance
local instance sourceBoundVector2Proper_r9649bf_1 : ProperSpace (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundMatrixProper_r9649bf_1 : ProperSpace (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (ProperSpace (E →L[ℝ] (I → I → ℝ)))
local instance sourceBoundFirstProper_r9649bf_1 : ProperSpace (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundRestProper_r9649bf_1 : ProperSpace (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundFullProper_r9649bf_1 : ProperSpace (SecondFieldSourceJet I) := inferInstance
def firstFieldJetHolder
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X E α)
    (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X (FirstFieldJet I) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair A U1) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U2 T0)) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair T1 T2) F1)

def secondFieldJetHolder (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet I) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (firstFieldJetHolder A U1 U2 T0 T1 T2 F1)
    (firstFieldJetHolder (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U3 S0)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T1 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T3 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα F2 S0)))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U3 DA) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair S0 (OAI.Analysis.Normed.Function.Holder.HolderMap.pair S1 S2)))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform control of the genuine second tangent source by lower jets only. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local notation "E" => CoordinateSpace n 4
attribute [local instance] sourceBoundMatrixValueGroup sourceBoundMatrixValueSpace
  sourceBoundScalar1Group sourceBoundScalar1Space sourceBoundScalar2Group sourceBoundScalar2Space
  sourceBoundScalar3Group sourceBoundScalar3Space sourceBoundVector1Group sourceBoundVector1Space
  sourceBoundVector2Group sourceBoundVector2Space sourceBoundVector3Group sourceBoundVector3Space
  sourceBoundMatrixGroup sourceBoundMatrixSpace sourceBoundFirstGroup sourceBoundFirstSpace
  sourceBoundRestGroup sourceBoundRestSpace sourceBoundFullGroup sourceBoundFullSpace

attribute [local instance] suG1 suS1
attribute [local instance] suG2 suS2
attribute [local instance] suG3 suS3
attribute [local instance] suV1 suW1
attribute [local instance] suV2 suW2
attribute [local instance] suV3 suW3

structure SecondSourceData (n : ℕ) (X : Type) [MetricSpace X] (α : ℝ) where
  U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] ℝ) α
  U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
  U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
  T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4) α
  T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4) α
  S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] ℝ) α
  F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α

def SecondSourceData.Bounded (a : SecondSourceData n X α) (R : ℝ) : Prop :=
  ‖a.U1‖ ≤ R ∧ ‖a.U2‖ ≤ R ∧ ‖a.U3‖ ≤ R ∧
  ‖a.T0‖ ≤ R ∧ ‖a.T1‖ ≤ R ∧ ‖a.T2‖ ≤ R ∧ ‖a.T3‖ ≤ R ∧
  ‖a.S0‖ ≤ R ∧ ‖a.S1‖ ≤ R ∧ ‖a.S2‖ ≤ R ∧ ‖a.F1‖ ≤ R ∧ ‖a.F2‖ ≤ R

def SecondSourceData.Realizes (a : SecondSourceData n X α)
    (u f : E → ℝ) (T S : E → E) (ι : X → E) : Prop :=
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U1 x = fderiv ℝ u (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T0 x = T (ι x)) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T1 x = fderiv ℝ T (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T2 x = fderiv ℝ (fderiv ℝ T) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S0 x = S (ι x)) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S1 x = fderiv ℝ S (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S2 x = fderiv ℝ (fderiv ℝ S) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.F1 x = fderiv ℝ f (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.F2 x = fderiv ℝ (fderiv ℝ f) (ι x))

def SecondSourceData.jet (a : SecondSourceData n X α) (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet (Fin n × Fin 4)) α :=
  secondFieldJetHolder hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3 a.S0 a.S1 a.S2 a.F1 a.F2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_PathSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance psG1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance psS1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_PathBackground
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance pbG1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pbS1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pbG2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_InitialSolution
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- The actual initial solution of the continuity path is the defining
function itself. In particular the path's solution set is nonempty. -/
def SmoothPathSolution.initial {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F : CoordinateSpace n 4 → ℝ)
    (hr : ContDiff ℝ 4 r) (hB : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F where
  t := 0
  parameter := by constructor <;> norm_num
  u := r
  smooth := hr
  periodic := hrper
  zero := fun _ hx ↦ hx
  positive := by
    intro x hx
    have hadd := quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots
      (hB.of_le (by norm_num)) (hr.of_le (by norm_num)) (1 : ℝ) x
    simp only [one_smul] at hadd
    rw [hadd, OAI.LinearAlgebra.Moore.complexify_add]
    exact Matrix.PosDef.posSemidef_add (hbase x hx.le) (hpos x hx.le)
  equation := by
    intro x _
    simp [densityPath, initialDensity]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ParameterJets
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance parameterHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.parameterJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.parameterJetFirstSpace
local instance parameterJetSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance parameterJetSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance parameterHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ClosedExtraction
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

local instance closedExtractionHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedExtractionFirstGroup
local instance closedExtractionFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_CurveTangents
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

local instance curveTangentsHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.curveTangentsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.curveTangentsFirstSpace
local instance curveTangentsSecondGroup_r9649bf_1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsSecondSpace_r9649bf_1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_InteriorRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance interiorRegularityHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularityFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularityFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularitySecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularitySecondSpace
local instance interiorRegularityHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_DerivativeShift
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Dirichlet.shiftFirstGroup
local instance shiftFirstSpace_r9649bf_1 : NormedSpace ℝ (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftSecondGroup_r9649bf_1 : NormedAddCommGroup
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftSecondSpace_r9649bf_1 : NormedSpace ℝ
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftC2Group : NormedAddCommGroup H := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_GeometricIFT
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Dirichlet.geometricIFTDualGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.geometricIFTDualSpace
local instance geometricIFTSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricIFTSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricIFTC2Group : NormedAddCommGroup H := inferInstance
local instance geometricIFTC2Space : NormedSpace ℝ H := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_C4Regularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
local instance roughC4DualGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance roughC4DualSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance roughC4SecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance roughC4SecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance roughC4C2Group : NormedAddCommGroup H := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_SmoothData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Dirichlet.smoothDataDualGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.smoothDataDualSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.smoothDataSecondGroup
local instance smoothDataSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance smoothDataC2Group_r9649bf_1 : NormedAddCommGroup H := inferInstance
local instance smoothDataC2Space_r9649bf_1 : NormedSpace ℝ H := inferInstance
local instance smoothDataC2Module_r9649bf_1 : Module ℝ H := inferInstance
local instance smoothDataC2Bounded_r9649bf_1 : IsBoundedSMul ℝ H := NormedSpace.toIsBoundedSMul
local instance smoothDataC2Continuous_r9649bf_1 : ContinuousSMul ℝ H := IsBoundedSMul.continuousSMul
local instance smoothDataC2AddZero : AddZeroClass H := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_IFT
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTDualGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTDualSpace
local instance parameterIFTSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterIFTC2Group : NormedAddCommGroup H := inferInstance
local instance parameterIFTC2Space : NormedSpace ℝ H := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_JetExtraction
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

local instance mixedParamHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.ParameterDeformation.mixedParamFirstGroup
local instance mixedParamFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance mixedParamSecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mixedParamSecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mixedParamHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_Regularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance parameterRegularityHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterRegularityFirstGroup
local instance parameterRegularityFirstSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularitySecondGroup_r9649bf_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularitySecondSpace_r9649bf_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularityHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end


