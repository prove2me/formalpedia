-- Prove2me | Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
-- name    : OAIQ538LSB006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:17:52.766646+00:00
-- url     : https://prove2.me/theorems/a606cd43-5012-50e5-a547-e7d39aca3a89
-- title:
--   Definitions bundle OAIQ538LSB006 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 288 declarations of OpenAI's Lean: 241 definitions, 3 inductive types or structures, 1 instance and 43 theorems. The definitions and types are `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterBaseEndGroup`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterBaseEndSpace`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTC2Module`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTDualGroup`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.parameterIFTDualSpace`, `OAI.Analysis.PDE.Dirichlet.PeriodicSchauderData`, `OAI.Analysis.PDE.Dirichlet.UniformPeriodicDoubleFieldBounds`, `OAI.Analysis.PDE.Dirichlet.boundedNormalData`, `OAI.Analysis.PDE.Dirichlet.boundedPositiveData`, `OAI.Analysis.PDE.Dirichlet.cellEuclideanReindex`, `OAI.Analysis.PDE.Dirichlet.cellPhysicalEquiv`, `OAI.Analysis.PDE.Dirichlet.closedC2Module`, `OAI.Analysis.PDE.Dirichlet.continuityInverseFirstGroup`, `OAI.Analysis.PDE.Dirichlet.densityPathLattice`, `OAI.Analysis.PDE.Dirichlet.derivativeC2Module`, `OAI.Analysis.PDE.Dirichlet.flG4`, `OAI.Analysis.PDE.Dirichlet.flS4`, `OAI.Analysis.PDE.Dirichlet.flattenFourSlots`, `OAI.Analysis.PDE.Dirichlet.fourthPathHolderNorm`, `OAI.Analysis.PDE.Dirichlet.geometricIFTC2Module`, `OAI.Analysis.PDE.Dirichlet.geometricIFTDualGroup`, `OAI.Analysis.PDE.Dirichlet.geometricIFTDualSpace`, `OAI.Analysis.PDE.Dirichlet.gradientCoordinateCLM`, `OAI.Analysis.PDE.Dirichlet.gradientCoordinateLinear`, `OAI.Analysis.PDE.Dirichlet.hessianMapBound`, `OAI.Analysis.PDE.Dirichlet.hessianMatrixOperatorNorm`, `OAI.Analysis.PDE.Dirichlet.interiorRegularitySecondSpace`, `OAI.Analysis.PDE.Dirichlet.inverseEstimateFirstGroup`, `OAI.Analysis.PDE.Dirichlet.inverseJacobian`, `OAI.Analysis.PDE.Dirichlet.inversePrincipalSymbol`, `OAI.Analysis.PDE.Dirichlet.iteratedConstantDirectional`, `OAI.Analysis.PDE.Dirichlet.jetValueEvaluation`, `OAI.Analysis.PDE.Dirichlet.jointChartCurvature`, `OAI.Analysis.PDE.Dirichlet.latticeCellEquiv`, `OAI.Analysis.PDE.Dirichlet.latticeCellLower`, `OAI.Analysis.PDE.Dirichlet.latticeCellUpper`, `OAI.Analysis.PDE.Dirichlet.linearizedSecondGroup`, `OAI.Analysis.PDE.Dirichlet.localizationSecondGroup`, `OAI.Analysis.PDE.Dirichlet.localizationSecondSpace`, `OAI.Analysis.PDE.Dirichlet.logCoefficientEndEndSpace` and 204 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `Normed_Function_Holder_Boundary_LogCoefficient`, `PDE_Dirichlet_Boundary_Continuity_Density`, `PDE_Dirichlet_Boundary_Continuity_Inverse`, `PDE_Dirichlet_Boundary_InverseEstimate`, `PDE_Dirichlet_Boundary_UniformInverse`, `PDE_Dirichlet_C2HolderPeriodicDerivative`, `PDE_Dirichlet_C2HolderPeriodicDerivativeValue`, `PDE_Dirichlet_C2HolderPeriodicSmooth`, `PDE_Dirichlet_CalculusJointChartFields`, `PDE_Dirichlet_CellTransport`, `PDE_Dirichlet_Coercivity`, `PDE_Dirichlet_CoordinateTransport`, `PDE_Dirichlet_Covariance`, `PDE_Dirichlet_EllipticData`, `PDE_Dirichlet_Fourth_FieldBackground`, `PDE_Dirichlet_Fourth_FieldEquation`, `PDE_Dirichlet_Fourth_Limit`, `PDE_Dirichlet_Fourth_LowerJets`, `PDE_Dirichlet_Fourth_SourceExpression`, `PDE_Dirichlet_Fourth_SourceJet`, `PDE_Dirichlet_Hessian`, `PDE_Dirichlet_HessianMapNorm`, `PDE_Dirichlet_LatticeCell`, `PDE_Dirichlet_LatticeCellGeometry`, `PDE_Dirichlet_NonlinearParameterJet`, `PDE_Dirichlet_NonlinearParameterMoore`, `PDE_Dirichlet_NormalBounded`, `PDE_Dirichlet_Path_FourthLimit`, `PDE_Dirichlet_Path_FourthRegularity`, `PDE_Dirichlet_Path_ThirdLimit`, `PDE_Dirichlet_Path_ThirdRegularity`, `PDE_Dirichlet_Periodic_Chart_LocalizationAlgebra`, `PDE_Dirichlet_PureNormal`, `PDE_Dirichlet_QuaternionCoordinates`, `PDE_Dirichlet_RawCellMoore`, `PDE_Dirichlet_RigidMotion`, `PDE_Dirichlet_Rough_Boundary_DifferentiatedEquation`, `PDE_Dirichlet_Rough_Boundary_HigherBootstrap`, `PDE_Dirichlet_Rough_Boundary_InverseJets`, `PDE_Dirichlet_Rough_Boundary_MooreResidual`, `PDE_Dirichlet_Rough_Boundary_ParameterJets`, `PDE_Dirichlet_Rough_Boundary_Periodization`, `PDE_Dirichlet_Rough_GeometricIFT`, `PDE_Dirichlet_Rough_InteriorRegularity`, `PDE_Dirichlet_Rough_Moore_DerivativeShift`, `PDE_Dirichlet_Rough_Moore_SmoothData`, `PDE_Dirichlet_Rough_Parameter_Base`, `PDE_Dirichlet_Rough_Parameter_IFT`, `PDE_Dirichlet_SchauderData`, `PDE_Dirichlet_Uniform_DoubleFields`, `PDE_Elliptic_Boundary_Chart_DriftSource`, `PDE_Elliptic_Boundary_CommutatorHolder`, `PDE_Elliptic_Boundary_Fourth_ChartJets`, `PDE_Elliptic_Boundary_Fourth_ChartSource`, `PDE_Elliptic_Boundary_Fourth_ComposeTensor`, `PDE_Elliptic_Boundary_Fourth_CompositionHolder`, `PDE_Elliptic_Boundary_Fourth_DoubleHolder`, `PDE_Elliptic_Boundary_Fourth_OperatorRecovery`, `PDE_Elliptic_Boundary_Fourth_Pullback`, `PDE_Elliptic_Boundary_Fourth_Tensor`, `PDE_Elliptic_Boundary_GaussianHopf`, `PDE_Elliptic_Boundary_HolderActions`, `PDE_Elliptic_Boundary_InteriorDepth`, `PDE_Elliptic_Boundary_LogFieldHolder`, `PDE_Elliptic_Boundary_Schauder_Drift`, `PDE_Elliptic_Boundary_Third_Absorption`, `PDE_Elliptic_Boundary_Third_ComposeTensor`, `PDE_Elliptic_Boundary_Third_CompositionHolder`, `PDE_Elliptic_Boundary_Third_LocalRecovery`, `PDE_Elliptic_Boundary_Third_LocalSchauder`, `PDE_Elliptic_Boundary_Third_NormSchauder`, `PDE_Elliptic_Boundary_Third_NormalRecovery`, `PDE_Elliptic_Boundary_TraceHolder`, `PDE_Elliptic_Calculus_Boundary_CoordinateSource`, `PDE_Elliptic_Calculus_Boundary_LogCoefficient`, `PDE_Elliptic_Calculus_Boundary_Solution`, `PDE_Elliptic_Calculus_Boundary_ThirdEstimate`, `PDE_Elliptic_Calculus_Boundary_UniformSource`, `PDE_Elliptic_SignedFrame`, `PDE_Energy_Comparison`, `PDE_Green_ActualSmooth`, `PDE_Green_EuclideanCell`, `PDE_Green_GreenAlgebra`, `PDE_Green_MovingFiberSmooth`, `PDE_Green_Physical_JointExtension`, `PDE_Green_Physical_Periodic`, `PDE_Green_ProductVolume`, `PDE_Nonlinear_CutoffJet`, `PDE_Nonlinear_LocalHolder`, `PDE_Schauder_Boundary_Jet_LiftCompact`, `PDE_Schauder_Boundary_Jet_LiftRaw`, `PDE_Schauder_Calculus_Boundary_KernelIntegral`, `PDE_Schauder_Calculus_Boundary_MollifierKernel`, `PDE_Schauder_Calculus_Boundary_PathData`, `PDE_Schauder_Calculus_Deformation_Fields`, `PDE_Schauder_Calculus_Deformation_Hessian`, `PDE_Schauder_Calculus_Deformation_Periodic`, `PDE_Schauder_Calculus_HolderPeriodicity`, `PDE_Schauder_Calculus_Schauder_Coefficient`, `PDE_Schauder_Calculus_Schauder_Cutoff`, `PDE_Schauder_Calculus_Schauder_DifferenceForcing`, `PDE_Schauder_Calculus_Schauder_DifferenceHolder`, `PDE_Schauder_Dirichlet_PathThirdGlobal`, `PDE_Schauder_Dirichlet_UniformThirdRegularity`, `PDE_Variational_CellIsometry`, `PDE_Variational_CellL2`, `PDE_Variational_CoordinateLattice`, `PDE_Variational_FundamentalDomain`, `PDE_Variational_PeriodizedTests`, `PDE_Variational_Tests`, `PDE_Variational_ZeroExtension`.
--
--   **Imports.** It imports the bundles `OAIQ538LSB000`, `OAIQ538LSB001`, `OAIQ538LSB002` and `OAIQ538LSB003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ538LSB008`, `OAIQ538LSB009` and `OAIQ538LSB010`; the statements `OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound`, `OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution`, `OAI.Analysis.PDE.Dirichlet.BanachPathLimit.exists_closed_fourth_derivative`, `OAI.Analysis.PDE.Dirichlet.exists_moore_second_source_bound_of_jet`, `OAI.Analysis.PDE.Dirichlet.hasC4PathLimits_of_uniform_fourth`, `OAI.Analysis.PDE.Elliptic.exists_composed_fourth_holder`, `OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data`, `OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_chart_jets`, `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_fourth_holder`, `OAI.Analysis.PDE.Elliptic.exists_physical_fourth_return`, `OAI.Analysis.PDE.Elliptic.exists_quadrilinear_holder_of_coordinates`, `OAI.Analysis.PDE.Elliptic.exists_uniform_fourth_holder_of_operator`, `OAI.Analysis.PDE.Elliptic.exists_uniform_subtracted_flat_holder`, `OAI.Analysis.PDE.Elliptic.uniform_boundary_third_schauder`, `OAI.Analysis.PDE.Schauder.DeformationFields.zero_slice_linearization_eq`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_fourth_holder`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_remainder_double_field_bounds` and `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_background_forcing_half`; the proofs of `OAI.Analysis.Fourier.LocalSmoothing.logarithmic_refinement`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior`, `OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound`, `OAI.Analysis.PDE.Concentration.packet_input_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_output_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution`, `OAI.Analysis.PDE.Dirichlet.BanachPathLimit.exists_closed_fourth_derivative`, `OAI.Analysis.PDE.Dirichlet.exists_moore_second_source_bound_of_jet`, `OAI.Analysis.PDE.Elliptic.exists_composed_third_holder`, `OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data`, `OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_chart_jets`, `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_fourth_holder`, `OAI.Analysis.PDE.Elliptic.exists_physical_fourth_return`, `OAI.Analysis.PDE.Elliptic.exists_quadrilinear_holder_of_coordinates`, `OAI.Analysis.PDE.Elliptic.exists_uniform_fourth_holder_of_operator`, `OAI.Analysis.PDE.Elliptic.exists_uniform_subtracted_flat_holder`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate` and `OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts`.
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
import Definitions.hex_80.hex_6c.Def_OAIQ538LSB000
import Definitions.hex_c2.hex_03.Def_OAIQ538LSB001
import Definitions.hex_d4.hex_0a.Def_OAIQ538LSB002
import Definitions.hex_1f.hex_fa.Def_OAIQ538LSB003

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

def realGradient {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Fin m × Fin s → ℝ :=
  fun i ↦ fderiv ℝ f x (coordinateVector i)

def quaternionGradient {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) : Fin m → Quaternion ℝ :=
  OAI.Analysis.Calculus.Quaternion.gradientMap e (realGradient f x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RigidMotion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quaternionic infinitesimal rotation used in the mixed boundary
derivative estimate of `sections/dirichlet.tex`. -/

open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

def quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) : Q :=
  ∑ i, star (x i) * y i

/-- Equation (dirichlet-rigid-motion), with the multiplication order retained. -/
def rigidMotionMatrix {ι : Type*} [Fintype ι] (ν v : ι → Q) : Matrix ι ι Q :=
  fun a b ↦ v a * star (ν b) - ν a * star (v b) -
    ν a * quaternionPairing ν v * star (ν b)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Covariance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

/-- The real matrix of left quaternionic multiplication, in four real slots. -/
def realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun i j ↦ (star (OAI.Analysis.Calculus.Quaternion.fourSlots i.2) * A i.1 j.1 * OAI.Analysis.Calculus.Quaternion.fourSlots j.2).re

def slotMatrix (n s : ℕ) (e : Fin s → Q) : Matrix (Fin n) (Fin n × Fin s) Q :=
  fun a j ↦ if a = j.1 then e j.2 else 0

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_QuaternionCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix RealInnerProductSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

def realVectorLift {ι : Type*} (x : ι → ℝ) : ι → Q := fun i ↦ algebraMap ℝ Q (x i)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_HessianMapNorm
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

local instance hessianMatrixOperatorNorm {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm

def hessianMapBound {n s : ℕ} (e : Fin s → Q) : ℝ := ‖hessianMatrixCLM (n := n) e‖

def gradientCoordinateLinear {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →ₗ[ℝ] (Fin n → Q) where
  toFun := fun x ↦ OAI.Analysis.Calculus.Quaternion.gradientMap e x
  map_add' := by
    intro x y
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.smul_apply, Finset.smul_sum, smul_smul]

def gradientCoordinateCLM {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →L[ℝ] (Fin n → Q) where
  toLinearMap := gradientCoordinateLinear e
  cont := (gradientCoordinateLinear e).continuous_of_finiteDimensional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_GaussianHopf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A quantitative Hopf barrier with an explicit bounded-forcing correction.
This is a real elliptic comparison argument, valid for variable coefficients. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def hopfBarrier (a R l k : ℝ) (x : E) : ℝ :=
  (-l) • gaussianBarrier a R x + (-k) • quadraticBarrier 0 R x

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Coercivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) : ℝ :=
  (quaternionForm C (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NormalBounded
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def quaternionTangentProjection {n : ℕ} (ν z : Fin n → Q) : Fin n → Q :=
  fun i ↦ z i - ν i * quaternionPairing ν z

def boundedNormalData (n : ℕ) (K L c : ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q)) :=
  {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ L ∧ p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
    ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
      (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_EllipticData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def boundedPositiveData (n : ℕ) (R m : ℝ) : Set (Matrix (Fin n) (Fin n) Q) :=
  {A | ‖A‖ ≤ R ∧ A.IsHermitian ∧ (∀ z, 0 ≤ (quaternionForm A z).re) ∧ m ≤ OAI.LinearAlgebra.Moore.mooreDet n A}

/-- The exact real rank-one symbol of log det H. -/
def logPrincipalSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) / OAI.LinearAlgebra.Moore.mooreDet n A

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LogCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Hölder bounds for the true logarithmic Moore coefficient.
The only denominator bound is the actual positive determinant bound; it
is also derived here from a uniform positive Hessian lower bound. -/

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction MatrixOrder ComplexOrder

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

local instance logCoefficientEndGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
local instance logCoefficientEndSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
local instance logCoefficientEndEndGroup_rb0451b_1 (n : ℕ) :
    NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance logCoefficientEndEndSpace (n : ℕ) :
    NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PureNormal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def realNormalRemainder {n s : ℕ} (ψ : CoordinateSpace n s → ℝ)
    (x ν : CoordinateSpace n s) : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun i j ↦ realHessian ψ x i j - fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Cutoff
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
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

theorem contDiff_radialCutoff (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (E := E) r) := by
  unfold radialCutoff
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => r⁻¹ • y) := contDiff_id.const_smul _
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => ‖r⁻¹ • y‖ ^ 2) := (contDiff_norm_sq ℝ).comp hlin
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => (4 - ‖r⁻¹ • y‖ ^ 2) / 3) :=
    (contDiff_const.sub hsq).div_const 3
  exact Real.smoothTransition.contDiff.comp harg

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Density
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

def densityPathLattice {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) (t : ℝ) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat :=
  (1-t) • F₀+t • F₁

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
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

local instance periodicC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

def flattenFourSlots (n : ℕ) :
    CoordinateSpace n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  coordinateReindex finProdFinEquiv

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenAlgebra
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real coefficient contractions for the quaternionic Green identities. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

def realCoefficientLinear {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := fun A ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q
  map_add' A B := by simp [OAI.Analysis.Calculus.Quaternion.realCoefficients, mul_add, add_mul]
  map_smul' c A := by simp [OAI.Analysis.Calculus.Quaternion.realCoefficients]

def realCoefficientCLM {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (realCoefficientLinear e p q).toContinuousLinearMap

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Energy_Comparison
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-segment energy comparison, with the cofactor estimate
derived from actual zero-boundary integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix Set _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder

def determinantMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)

def determinantSegmentEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
    OAI.LinearAlgebra.Moore.mooreDet n (t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
      (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)

def cofactorBackgroundMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)

end OAI.Analysis.PDE.Energy
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CellL2
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Variational.inner_coordinateTestVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem continuous_cellGradient {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (cellGradient u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single i 1))

theorem cellGradient_add {u v : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    cellGradient (u + v) = cellGradient u + cellGradient v := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_add (hu x) (hv x), add_apply]
  rfl

theorem cellGradient_smul (c : ℝ) {u : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) : cellGradient (c • u) = c • cellGradient u := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_const_smul (hu x), smul_apply]
  rfl

theorem memLp_continuous_cell {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f : CellCoordinates m → H} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_Icc

def cellToL2 {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    Lp H 2 (volume.restrict (Icc a b)) := (memLp_continuous_cell a b hf).toLp f

theorem cellToL2_congr {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f g : CellCoordinates m → H}
    (hf : Continuous f) (hg : Continuous g) (h : f = g) :
    cellToL2 a b f hf = cellToL2 a b g hg := by subst g; rfl

theorem cellGradientToL2_add (a b : CellCoordinates m) {u v : CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    cellToL2 a b (cellGradient (u+v)) (continuous_cellGradient (hu.add hv)) =
      cellToL2 a b (cellGradient u) (continuous_cellGradient hu) +
      cellToL2 a b (cellGradient v) (continuous_cellGradient hv) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.add hv))
    ((continuous_cellGradient hu).add (continuous_cellGradient hv))
    (cellGradient_add (hu.differentiable (by norm_num))
      (hv.differentiable (by norm_num)))).trans rfl

theorem cellGradientToL2_smul (a b : CellCoordinates m) (c : ℝ)
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    cellToL2 a b (cellGradient (c • u)) (continuous_cellGradient (hu.const_smul c)) =
      c • cellToL2 a b (cellGradient u) (continuous_cellGradient hu) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.const_smul c))
    ((continuous_cellGradient hu).const_smul c)
    (cellGradient_smul c (hu.differentiable (by norm_num)))).trans rfl

theorem norm_sq_cellToL2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    ‖cellToL2 a b f hf‖ ^ 2 = ∫ x in Icc a b, ‖f x‖ ^ 2 :=
  norm_sq_toLp_eq_integral (memLp_continuous_cell a b hf)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Tests
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Variational.inner_coordinateTestVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Smooth tests vanish off the Dirichlet domain and respect the specified period vectors.
The periods impose no additional zero boundary condition on a fundamental cell. -/
def periodicTestSubmodule (Ω P : Set (CellCoordinates m)) :
    Submodule ℝ (CellCoordinates m → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ (∀ x ∉ Ω, u x = 0) ∧
    ∀ p ∈ P, ∀ x, u (x + p) = u x}
  zero_mem' := ⟨contDiff_const, by simp, by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.add hv.1, by intro x hx; simp [hu.2.1 x hx, hv.2.1 x hx],
      by intro p hp x; simp only [Pi.add_apply, hu.2.2 p hp, hv.2.2 p hp]⟩
  smul_mem' := by
    intro c u hu
    exact ⟨hu.1.const_smul c, by intro x hx; simp [hu.2.1 x hx],
      by intro p hp x; simp only [Pi.smul_apply, hu.2.2 p hp]⟩

abbrev PeriodicTests (Ω P : Set (CellCoordinates m)) := periodicTestSubmodule Ω P

theorem periodicTest_contDiff_one {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ 1 (u : CellCoordinates m → ℝ) := u.property.1.of_le (by norm_num)

def testGradientMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp (CellVectors m) 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b (cellGradient u)
    (continuous_cellGradient (periodicTest_contDiff_one u))
  map_add' u v := by
    exact cellGradientToL2_add a b (periodicTest_contDiff_one u) (periodicTest_contDiff_one v)
  map_smul' c u := by
    exact cellGradientToL2_smul a b c (periodicTest_contDiff_one u)

/-- The zero-Dirichlet periodic energy space, realized as the closed space of actual L²
gradients of smooth periodic tests. -/
abbrev PeriodicH10 (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :=
  GradientCompletion (testGradientMap a b Ω P)

def periodicTestEmbedding (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] PeriodicH10 a b Ω P := testGradient (testGradientMap a b Ω P)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ZeroExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def cellInterior (a b : CellCoordinates m) : Set (CellCoordinates m) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CoordinateLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def coordinatePeriodShift (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    (J → ℤ) →+ CellCoordinates m where
  toFun z i := if hi : i ∈ J then (z ⟨i,hi⟩ : ℝ) * L i else 0
  map_zero' := by ext i; simp
  map_add' z w := by
    ext i
    by_cases hi : i∈J <;> simp [hi, add_mul]

@[simp] theorem coordinatePeriodShift_apply (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (z : J → ℤ) (i : J) :
    coordinatePeriodShift J L z i = (z i : ℝ) * L i := by
  simp [coordinatePeriodShift, i.property]

def coordinatePeriodSet (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    Set (CellCoordinates m) := Set.range (coordinatePeriodShift J L)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodizedTests
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem isOpen_cellInterior (a b : CellCoordinates m) : IsOpen (cellInterior a b) := by
  change IsOpen {x : CellCoordinates m | ∀ i, a i < x i ∧ x i < b i}
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

theorem ae_cellInterior (a b : CellCoordinates m) :
    ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ cellInterior a b := by
  have h : cellInterior a b =ᵐ[volume] Icc a b := by
    simpa only [cellInterior, Set.pi, Set.mem_univ, forall_const, volume_pi, Set.mem_Ioo] using
      (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (m+1) ↦ (volume : Measure ℝ))
        (f := a) (g := b))
  rw [Measure.restrict_congr_set h.symm]
  exact ae_restrict_mem (isOpen_cellInterior a b).measurableSet

end OAI.Analysis.PDE.Variational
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

open OAI.Analysis.Normed.Function.Holder

instance instEuclideanHessianNormedSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_FundamentalDomain
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped Pointwise
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

abbrev CoordinatePeriodGroup (J : Finset (Fin (m+1))) (L : CellCoordinates m) :=
  ↥(coordinatePeriodShift J L).range

def periodicStrip (J : Finset (Fin (m+1))) (a L : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i∈J, a i ≤ x i ∧ x i < a i + L i}

theorem measurableSet_periodicStrip (J : Finset (Fin (m+1)))
    (a L : CellCoordinates m) : MeasurableSet (periodicStrip J a L) := by
  simp only [periodicStrip, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

theorem isAddFundamentalDomain_periodicStrip (J : Finset (Fin (m+1)))
    (a L : CellCoordinates m) (hL : ∀ i∈J, 0<L i) :
    IsAddFundamentalDomain (CoordinatePeriodGroup J L) (periodicStrip J a L) volume := by
  apply IsAddFundamentalDomain.mk' (measurableSet_periodicStrip J a L).nullMeasurableSet
  intro x
  let z : J → ℤ := fun i ↦ (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose
  have hz (i : J) : a i ≤ (z i:ℝ)*L i+x i ∧ (z i:ℝ)*L i+x i<a i+L i :=
    (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose_spec.1
  refine ⟨⟨coordinatePeriodShift J L z, z, rfl⟩, ?_, ?_⟩
  · intro i hi
    change a i ≤ (coordinatePeriodShift J L z + x) i ∧
      (coordinatePeriodShift J L z + x) i < a i+L i
    simp only [Pi.add_apply]
    rw [show coordinatePeriodShift J L z i = (z ⟨i,hi⟩:ℝ)*L i from
      coordinatePeriodShift_apply J L z ⟨i,hi⟩]
    exact hz ⟨i,hi⟩
  · rintro ⟨g, w, rfl⟩ hg
    have hw : w = z := by
      funext i
      apply (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose_spec.2
      specialize hg i i.property
      change a i ≤ (coordinatePeriodShift J L w + x) i ∧
        (coordinatePeriodShift J L w + x) i < a i+L i at hg
      simpa only [Pi.add_apply, coordinatePeriodShift_apply] using hg
    apply Subtype.ext
    exact congrArg (coordinatePeriodShift J L) hw

theorem periodicStrip_integral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a c L : CellCoordinates m) (hL : ∀ i∈J, 0<L i)
    (f : CellCoordinates m → H)
    (hf : ∀ z x, f (x+coordinatePeriodShift J L z)=f x) :
    (∫ x in periodicStrip J a L, f x) = ∫ x in periodicStrip J c L, f x := by
  have hcount : (Set.range (coordinatePeriodShift J L)).Countable := Set.countable_range _
  let : Countable (CoordinatePeriodGroup J L) := hcount.to_subtype
  let : VAddInvariantMeasure (CoordinatePeriodGroup J L) (CellCoordinates m) volume :=
    ⟨fun g s _ ↦ measure_preimage_add _ _ _⟩
  apply (isAddFundamentalDomain_periodicStrip J a L hL).setIntegral_eq
    (isAddFundamentalDomain_periodicStrip J c L hL)
  rintro ⟨g, z, rfl⟩ x
  change f (coordinatePeriodShift J L z+x)=f x
  simpa only [add_comm] using hf z x

def transverseBox (J : Finset (Fin (m+1))) (a b : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i, i∉J → a i≤x i ∧ x i≤b i}

theorem measurableSet_transverseBox (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) : MeasurableSet (transverseBox J a b) := by
  simp only [transverseBox, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)

theorem transverseBox_add_shift (J : Finset (Fin (m+1)))
    (a b L : CellCoordinates m) (z : J→ℤ) (x : CellCoordinates m) :
    x+coordinatePeriodShift J L z ∈ transverseBox J a b ↔ x∈transverseBox J a b := by
  have hz (i : Fin (m+1)) (hi : i∉J) : coordinatePeriodShift J L z i=0 := by
    change (if hi : i∈J then (z ⟨i,hi⟩:ℝ)*L i else 0)=0
    simp only [dite_eq_right hi]
  simp only [transverseBox, Set.mem_ofPred_eq, Pi.add_apply]
  constructor <;> intro h i hi <;> simpa only [hz i hi, add_zero] using h i hi

theorem transverseBox_inter_periodicStrip_ae (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) :
    ((transverseBox J a b : Set (CellCoordinates m)) ∩ periodicStrip J a (b-a) : Set (CellCoordinates m))
      =ᵐ[volume] (Icc a b : Set (CellCoordinates m)) := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (ae_cellInterior a b)
  filter_upwards [h] with x hx
  apply propext
  constructor
  · intro hmem
    constructor <;> intro i <;> by_cases hi : i∈J
    · exact (hmem.2 i hi).1
    · exact (hmem.1 i hi).1
    · have := (hmem.2 i hi).2; simp only [Pi.sub_apply] at this <;> linarith
    · exact (hmem.1 i hi).2
  · intro hmem
    refine ⟨fun i hi ↦ ⟨hmem.1 i,hmem.2 i⟩, ?_⟩
    intro i hi
    exact ⟨hmem.1 i, by simpa only [Pi.sub_apply, add_sub_cancel] using (hx hmem i).2⟩

theorem integral_transverseBox_indicator_strip {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (f : CellCoordinates m→H) :
    (∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x) =
      ∫ x in Icc a b, f x := by
  rw [integral_indicator (measurableSet_transverseBox J a b),
    Measure.restrict_restrict (measurableSet_transverseBox J a b),
    Measure.restrict_congr_set (transverseBox_inter_periodicStrip_ae J a b)]

/-- A periodic integral is independent of the choice of its periodic-coordinate
cell origin; the transverse-coordinate intervals are kept fixed. -/
theorem periodic_cell_integral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→H)
    (hf : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    (∫ x in Icc a b, f x) = ∫ x in Icc c d, f x := by
  have ht : transverseBox J c d=transverseBox J a b := by
    ext x
    constructor <;> intro hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
  have hp (z : J→ℤ) (x : CellCoordinates m) :
      (transverseBox J a b).indicator f (x+coordinatePeriodShift J (b-a) z)=
        (transverseBox J a b).indicator f x := by
    have hm := transverseBox_add_shift J a b (b-a) z x
    by_cases hx : x∈transverseBox J a b
    · simp only [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), hf]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  calc
    _ = ∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x :=
      (integral_transverseBox_indicator_strip J a b f).symm
    _ = ∫ x in periodicStrip J c (b-a), (transverseBox J a b).indicator f x :=
      periodicStrip_integral_eq J a c (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)) _ hp
    _ = _ := by
      rw [← hlen, ← ht]
      exact integral_transverseBox_indicator_strip J c d f

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CellIsometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem cellGradient_periodic {u : CellCoordinates m→ℝ} {p : CellCoordinates m}
    (h : ∀ x, u (x+p)=u x) (x : CellCoordinates m) :
    cellGradient u (x+p)=cellGradient u x := by
  have heq : (fun x ↦ u (x+p))=u := funext h
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := x) p
  rw [heq] at hd
  ext i
  simp only [cellGradient_apply, hd]

theorem norm_testGradientMap_cell_eq
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (u : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    ‖testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u‖ =
      ‖testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u‖ := by
  have hs : ‖testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u‖^2 =
      ‖testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u‖^2 := by
    change ‖cellToL2 c d (cellGradient u) (continuous_cellGradient (periodicTest_contDiff_one u))‖^2 =
      ‖cellToL2 a b (cellGradient u) (continuous_cellGradient (periodicTest_contDiff_one u))‖^2
    rw [norm_sq_cellToL2, norm_sq_cellToL2]
    apply (periodic_cell_integral_eq J a b c d hL hlen ha hb _ _).symm
    intro z x
    rw [cellGradient_periodic (u.property.2.2 _ ⟨z,rfl⟩)]
  nlinarith [norm_nonneg (testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u),
    norm_nonneg (testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u)]

/-- The true periodic energy space is independent, isometrically, of the
periodic cell origin. Both sides remain completions of actual test gradients. -/
def periodicCellIsometry
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)) ≃ₗᵢ[ℝ]
      PeriodicH10 c d Ω (coordinatePeriodSet J (b-a)) :=
  completionIsometry _ _ (norm_testGradientMap_cell_eq J a b c d hL hlen ha hb Ω)

@[simp] theorem periodicCellIsometry_test
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (u : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    periodicCellIsometry J a b c d hL hlen ha hb Ω (periodicTestEmbedding a b Ω _ u)=
      periodicTestEmbedding c d Ω _ u := by
  apply completionIsometry_test

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CellTransport
attribute [-simp] _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Variational.coordinatePeriodShift_apply _root_.OAI.Analysis.PDE.Variational.periodicCellIsometry_test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion

variable {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The raw coordinates used by the variational solver and the orthonormal
coordinates used by the Moore Hessian describe the same real vector space. -/
def cellEuclideanReindex (e : Fin (m + 1) ≃ I) :
    OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.trans
    (coordinateReindex e).toContinuousLinearEquiv

@[simp] theorem cellEuclideanReindex_single (e : Fin (m + 1) ≃ I) (i : Fin (m + 1)) :
    cellEuclideanReindex e (Pi.single i 1) = EuclideanSpace.single (e i) 1 := by
  change coordinateReindex e (EuclideanSpace.single i 1) = _
  exact coordinateReindex_single e i 1

omit [DecidableEq I] in
@[simp] theorem coordinateReindex_apply_image (e : Fin (m + 1) ≃ I)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (m + 1)) : coordinateReindex e v (e i) = v i := by
  change v (e.symm (e i)) = v i
  rw [e.symm_apply_apply]

omit [DecidableEq I] in
@[simp] theorem coordinateReindex_symm_apply_coordinate (e : Fin (m + 1) ≃ I)
    (v : EuclideanSpace ℝ I) (i : Fin (m + 1)) : coordinateReindex e.symm v i = v (e i) := rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RawCellMoore
attribute [-simp] _root_.OAI.Analysis.PDE.Variational.coordinatePeriodShift_apply _root_.OAI.Analysis.PDE.Variational.periodicCellIsometry_test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

def rawCellEuclidean (m : ℕ) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  cellEuclideanReindex (Equiv.refl (Fin (m + 1)))

@[simp] theorem rawCellEuclidean_apply {m : ℕ} (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    rawCellEuclidean m x = WithLp.toLp 2 x := rfl

section Coefficients
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def cellPhysicalEquiv (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] F :=
  (rawCellEuclidean m).trans L

def rawCellCoefficient (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F) (A : F → F →L[ℝ] F)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  linearPullbackCoefficient L A (rawCellEuclidean m x)

end Coefficients

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]

/-- Coordinates adapted to a given lattice and transverse splitting. No
orthogonality of the lattice basis is required. -/
def latticeCellEquiv (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] E :=
  (((b.prod c).reindex d.symm).equivFun.symm.toContinuousLinearEquiv).trans e.symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeCellGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]

def latticeCellLower (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  fun i ↦ if (d i).isLeft then 0 else -R

def latticeCellUpper (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  fun i ↦ if (d i).isLeft then 1 else R

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LogFieldHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary Hölder control of a genuine tangent derivative of a solution
of the quaternionic Monge–Ampère equation. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

def chartFieldNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ (fieldDerivative u T) (F z) (fderiv ℝ F z v)

end OAI.Analysis.PDE.Elliptic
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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

theorem exists_holder_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (hfc : HasCompactSupport f) (x₀ : E)
    {r R α C : ℝ} (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x := by
  obtain ⟨M, hb⟩ := hfc.exists_bound_of_continuous hf
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hb 0)
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  have hh' : ∀ x y, ‖b x - b y‖ ≤ (C + 2 * M / (R - r) ^ α) * dist x y ^ α := by
    intro x y
    change ‖f x - f y‖ ≤ _
    simpa only [dist_eq_norm] using holder_of_support_separated f x₀ hrR hα hC hM hs hb hh x y
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh', fun _ => rfl⟩

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_CutoffJet
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A compactly supported C²,α localization with its genuine global Hölder jets. -/

noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

theorem cutoff_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x =
      χ x • fderiv ℝ (fderiv ℝ u) x + cutoffCommutator χ u x := by
  ext v w
  simp only [cutoffCommutator, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  ring

attribute [local instance] OAI.Analysis.PDE.Nonlinear.cutoffFirstGroup
attribute [local instance] OAI.Analysis.PDE.Nonlinear.cutoffFirstSpace
attribute [local instance] OAI.Analysis.PDE.Nonlinear.cutoffSecondGroup
attribute [local instance] OAI.Analysis.PDE.Nonlinear.cutoffSecondSpace
theorem exists_cutoff_hessian_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (x₀ : E) {r R α C : ℝ}
    (hrR : r < R) (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hs : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x := by
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hDD.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR))
  obtain ⟨K, hK, _, hKh⟩ := OAI.Analysis.PDE.Schauder.compact_C1_holder χ (hχ.of_le (by norm_num)) hχc hα hα1
  have hprod : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y‖ ≤
        (C + K * M) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have he : χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y =
        χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) +
        (χ x - χ y) • fderiv ℝ (fderiv ℝ u) x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)‖ +
          ‖(χ x - χ y) • fderiv ℝ (fderiv ℝ u) x‖ := norm_add_le _ _
      _ = |χ y| * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ +
          |χ x - χ y| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · apply mul_le_mul _ (hh x hx y hy) (norm_nonneg _) (by norm_num)
          rw [abs_of_nonneg (hχ01 y).1]
          exact (hχ01 y).2
        · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hKh x y) (hM x hx)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨H, hH⟩ := exists_holder_of_support_separated
    (fun x => χ x • fderiv ℝ (fderiv ℝ u) x) (hχ.continuous.smul hDD)
    hχc.smul_right x₀ hrR hα (by positivity) (by intro x hx; rw [hs x hx, zero_smul]) hprod
  let B := OAI.Analysis.PDE.Schauder.compactC1Holder (cutoffCommutator χ u) (contDiff_cutoffCommutator χ u hχ hu)
    (hasCompactSupport_cutoffCommutator χ u hχc) hα hα1
  refine ⟨H + B, ?_⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value H x + cutoffCommutator χ u x = _
  rw [hH x, cutoff_hessian χ u (hχ.of_le (by norm_num)) hu]

end OAI.Analysis.PDE.Nonlinear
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

attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationFirstSpace
local instance localizationSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Drift
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def inverseChartDrift (A : E → E →L[ℝ] E) (G P : E → E) (y : E) : E :=
  fderiv ℝ P (G y) (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_KernelIntegral
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiating smooth compact kernels against a merely continuous weight.+No derivative of the weight is required. -/

noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
theorem hasFDerivAt_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, w t • K (y, s t) ∂μ)
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × T => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : MapsTo (fun p : E × T => (p.1, s p.2)) (U ×ˢ univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × T => w p.2 • K (p.1, s p.2)) (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn.smul (hK.continuousOn.comp hmap.continuousOn hmaps)
  have hd (y : E) (hy : y ∈ U) (t : T) :
      HasFDerivAt (fun z => w t • K (z, s t)) (w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (y, s t)) y :=
    (OAI.Analysis.PDE.Green.hasFDerivAt_first_section hΩ hK y (s t) (hdom y hy t)).const_smul (w t)
  have hdcont : ContinuousOn (fun p : E × T =>
      fderiv ℝ (fun z => w p.2 • K (z, s p.2)) p.1) (U ×ˢ univ) := by
    apply ((hw.comp continuous_snd).continuousOn.smul
      ((OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK).continuousOn.comp hmap.continuousOn hmaps)).congr
    intro p hp
    exact (hd p.1 hp.1 p.2).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => w t • K (y, s t)) hx hcont hdcont
    (fun y hy t => (hd y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => w t • K (y, s t)) x) =
      (fun t => w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t)) := funext fun t => (hd x hx t).fderiv
  rw [he] at h
  exact h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierKernel
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual moving-scale smoothing kernel and its change-of-variables formula. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

def boundarySmoothingKernel (m : ℕ)
    (q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (|q.1.1| ^ m)⁻¹ * (boundaryMollifier m).normed volume (q.1.1⁻¹ • (q.1.2 - q.2))

theorem contDiffOn_boundarySmoothingKernel (m : ℕ) :
    ContDiffOn ℝ ∞ (boundarySmoothingKernel m) {q | q.1.1 ≠ 0} := by
  intro q hq
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.1) q :=
    contDiffAt_fst.fst
  have hz : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.2 - p.2) q :=
    contDiffAt_fst.snd.sub contDiffAt_snd
  have harg := (ht.inv hq).smul hz
  have hρ : ContDiff ℝ ∞ ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).contDiff_normed (μ := volume)
  exact (((ht.abs hq).pow m).inv (pow_ne_zero _ (abs_ne_zero.mpr hq))).mul
    (hρ.contDiffAt.comp q harg) |>.contDiffWithinAt

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRaw
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem boundaryLiftRegularization_value_eq (e : E) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (a : BoundaryLiftRegularization (innerSL ℝ e) α)
    (ha : a.s = fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) :
    a.value = regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) := by
  ext x
  simp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.value, regularizedBoundaryLift, ha]
  rfl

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

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance compactLiftSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.compactLiftFirstSpace
local instance compactLiftSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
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

/-- Data for a genuine periodic elliptic equation. This record indexes
all admissible equations at once, so the global constant is uniform in
the coefficient field, forcing, and solution. -/
structure PeriodicSchauderData
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α ell Λ N : ℝ) where
  coefficient : E → E →L[ℝ] E
  coefficient_continuous : Continuous coefficient
  coefficient_symmetric : ∀ x, r x ≤ 0 → (coefficient x).toLinearMap.IsSymmetric
  elliptic_lower : ∀ x, r x ≤ 0 → ∀ v : E,
    ell*‖v‖^2 ≤ inner ℝ v (coefficient x v)
  elliptic_upper : ∀ x, r x ≤ 0 → ∀ v : E,
    inner ℝ v (coefficient x v) ≤ Λ*‖v‖^2
  coefficient_norm : ∀ x, r x ≤ 0 → ‖coefficient x‖ ≤ N
  coefficient_holder : ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖coefficient x-coefficient y‖ ≤ N*dist x y^α
  solution : E → ℝ
  solution_smooth : ContDiff ℝ 3 solution
  solution_periodic : LatticePeriodic e b solution
  solution_zero : ∀ x, r x = 0 → solution x = 0
  forcing : E → ℝ
  forcingBound : ℝ
  forcingBound_nonneg : 0 ≤ forcingBound
  forcing_norm : ∀ x, r x ≤ 0 → |forcing x| ≤ forcingBound
  forcing_holder : ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    |forcing x-forcing y| ≤ forcingBound*dist x y^α
  equation : ∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace coefficient solution x = forcing x
  jets : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α
  jets_value : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value jets x = solution x
  jets_first : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative jets x = fderiv ℝ solution x
  jets_second : ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jets x = fderiv ℝ (fderiv ℝ solution) x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicDerivativeValue
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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

local instance closedC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicDerivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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

local instance derivativeC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance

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
local instance continuityInverseFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_InverseEstimate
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
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace n 4
local instance inverseEstimateFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_ThirdLimit
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance pathThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

def signedFrame (b : OrthonormalBasis I ℝ E) : SignedFrameIndex I → E
  | .inl i => b i
  | .inr (.inl p) => b p.2 + b p.1
  | .inr (.inr p) => b p.2 - b p.1

def signedCoefficient (a : I → I → ℝ) (eps : ℝ) : SignedFrameIndex I → ℝ
  | .inl i => a i i - eps * Fintype.card I
  | .inr (.inl p) => (eps + offDiagonal a p.2 p.1) / 4
  | .inr (.inr p) => (eps - offDiagonal a p.2 p.1) / 4

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InteriorDepth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual interior Hessian oscillation at a fixed fraction of the boundary
depth. Both the interior ball and its Evans--Krylov bound are derived. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

local instance instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceHAddNatOfNat {n : ℕ} : NormedAddCommGroup
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PathThirdGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance pathGlobalThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_ThirdRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance pathRegThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathRegThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathRegThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathRegThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathRegThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

section Commutator

attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldSecondSpace
def holderFieldCommutator (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate A b)) (holderEvaluate J b) +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderEvaluate H b) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J (holderEvaluate A b)) +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K (holderEvaluate A b)) b)

end Commutator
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
def holderThirdComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_NormalRecovery
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Recovery of the missing pure-normal third derivative from the actual
elliptic equation. Every other third derivative is a derivative of a
tangential first derivative, by the proved Schwarz identities. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The known third derivative indexed by a non-pure-normal pair. -/
def tangentThirdEntry (u : EuclideanSpace ℝ I → ℝ) (k i j : I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  if i = k then
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single j 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  else
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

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
def thirdBasisComponent {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α) (i j k : I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
  holderThirdComposeComponent (X := S) («E» := E) hα D H T J K L
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

local instance thirdRecoverySecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdRecoveryFirstSpace
local instance thirdRecoverySecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdLocalFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdLocalFirstSpace
local instance thirdLocalSecondGroup_rb0451b_1 {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalSecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance thirdNormSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormFirstSpace
local instance thirdNormSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormFirstGroup
local instance thirdNormThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdNormThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_DriftSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The drift in a differentiated curved-chart equation is controlled by
the original C²,α jets. It does not cost a third derivative. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndSecondSpace
def holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J V)) (holderEvaluate J e) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K V) e)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_TraceHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The prescribed boundary extension contributes an explicit controlled
Hölder source when subtracted from a differentiated chart equation. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderEndSpace
def holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H
    (holderEvaluate A (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_UniformSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform forcing for the true differentiated nonlinear equation in a
fixed smooth chart. All constants precede the varying potential. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

variable {n : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance uniformSourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance uniformSourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance uniformSourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformSourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformSourceEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance uniformSourceEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance uniformSourceEndSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance uniformSourceEndSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_CoordinateSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Simultaneously controlled forcing in all flat coordinate directions,
including the normal direction required by the normal-jet recovery. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance coordinateSourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance coordinateSourceEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_Solution
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Explicit varying data for the nonlinear boundary third-derivative
estimate. No third-derivative norm or differentiated PDE is assumed. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance boundarySolutionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance boundarySolutionEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local instance thirdEstimateSecondGroup : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateFirstSpace
local instance thirdEstimateSecondSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateFirstGroup
local instance thirdEstimateThirdGroup : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateThirdSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericThirdSpace
local instance physicalThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatFirstGroup : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatFirstSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatSecondGroup_rb0451b_1 : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatSecondSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatThirdGroup : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatThirdSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_LogCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

local instance actualLogEndGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
local instance actualLogEndSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_PathData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance boundaryPathFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance boundaryPathEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_UniformThirdRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance uniformThird1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_UniformInverse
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
local instance uniformInverseFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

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

/-- Pullback of an inverse Hessian to a fixed spatial chart. -/
def jointChartCurvature (P : E → X) (G : X → E)
    (J : Z × E → V →L[ℝ] E) (K : Z × E → V →L[ℝ] V →L[ℝ] E)
    (q : Z × X) : V →L[ℝ] V →L[ℝ] X :=
  composeChartCurvature (fderiv ℝ P (G q.2)) (fderiv ℝ (fderiv ℝ P) (G q.2))
    (J (q.1,G q.2)) (K (q.1,G q.2))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_DifferenceHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Difference quotients preserve the Hölder exponent with a derivative-controlled norm. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak

theorem differenceQuotient_holder_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    (∀ x, ‖OAI.Analysis.PDE.Weak.differenceQuotient v h u x‖ ≤ ‖D‖ * ‖v‖) ∧
    (∀ x y, ‖OAI.Analysis.PDE.Weak.differenceQuotient v h u x - OAI.Analysis.PDE.Weak.differenceQuotient v h u y‖ ≤
      (‖D‖ * ‖v‖) * (dist x y) ^ α) := by
  have hc (x : E) : Continuous (fun t : ℝ => fderiv ℝ u (x + t • (h • v)) v) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  constructor
  · intro x
    rw [OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v x hh]
    have hb (t : ℝ) (_ : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖fderiv ℝ u (x + t • (h • v)) v‖ ≤ ‖D‖ * ‖v‖ := by
      rw [← hD]
      exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value D _).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le D _) (norm_nonneg v))
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  · intro x y
    rw [OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v x hh, OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v y hh,
      ← intervalIntegral.integral_sub ((hc x).intervalIntegrable 0 1) ((hc y).intervalIntegrable 0 1)]
    have hb (t : ℝ) (_ : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖fderiv ℝ u (x + t • (h • v)) v - fderiv ℝ u (y + t • (h • v)) v‖ ≤
          (‖D‖ * ‖v‖) * (dist x y) ^ α := by
      rw [← hD, ← hD, ← sub_apply]
      have hdist : dist (x + t • (h • v)) (y + t • (h • v)) = dist x y := dist_add_right _ _ _
      calc
        _ ≤ ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value D (x + t • (h • v)) - OAI.Analysis.Normed.Function.Holder.HolderMap.value D (y + t • (h • v))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * (dist x y) ^ α) * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
          simpa only [hdist] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le D (x + t • (h • v)) (y + t • (h • v))
        _ = _ := by ring
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb

def differenceHolder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  have hb := differenceQuotient_holder_bounds u hu D hD v hh
  have hc : Continuous (OAI.Analysis.PDE.Weak.differenceQuotient v h u) :=
    continuous_const.smul ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous)
  let f : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (OAI.Analysis.PDE.Weak.differenceQuotient v h u) hc (‖D‖ * ‖v‖) hb.1
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hb.2

@[simp] theorem differenceHolder_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (differenceHolder hα u hu D hD v hh) x = OAI.Analysis.PDE.Weak.differenceQuotient v h u x := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_DifferenceForcing
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniformly bounded Hölder forcing for the differentiated equation. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak

def holderTranslation {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α :=
  holderIsometricPullback hα (fun x => x + z) (Isometry.of_dist_eq (fun _ _ => dist_add_right _ _ _)) f

@[simp] theorem holderTranslation_value {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderTranslation hα f z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x + z) := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_FieldEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Two variable-field derivatives of the actual Moore equation. The source
is expressed using at most third derivatives of the potential. -/

noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

def mooreFirstFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  OAI.Analysis.PDE.Elliptic.fieldDerivative f T x +
    indexedFieldCorrection (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x

def mooreSecondFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  OAI.Analysis.PDE.Elliptic.fieldDerivative (mooreFirstFieldForcing u f T) S x +
    indexedFieldCommutator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_FieldBackground
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Removing the prescribed boundary value in the second tangent equation. -/

noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

def mooreSecondBackgroundForcing {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  mooreSecondFieldForcing u f T S x -
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_LowerJets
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
local instance lowerJets1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance lowerJets1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance lowerJets2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerJets2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerJets3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerJets3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_FourthLimit
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

@[instance_reducible]
def fourthPathHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance pathFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthHolderNorm {r : E → ℝ} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α) :=
  fourthPathHolderNorm _ _ α

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_FourthRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance pathFourthRegFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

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
/-- The actual fourth derivative is represented by a Hölder field with this bound. -/
def HasFourthHolderBound (S : Set E) (α : ℝ) (u : E → ℝ) (M : ℝ) : Prop :=
  ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
    ‖Q‖ ≤ M

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_Limit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Closed C⁴ regularity of actual Banach path limits from uniform fourth
Hölder fields. The third-order estimate is already a consequence of the
fixed data and is not an additional hypothesis in the final theorem. -/
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG1
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS1
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG2
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS2
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG3
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS3
local instance flG4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The first differentiated equation is a smooth function of an explicit
finite jet. Its derivative uses only the third jet of the unknown. -/
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMModule
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetEuclideanAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetEuclideanModule
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalar1Space
local instance sourceJetScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Space_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVector1Space
local instance sourceJetVector2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector3Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector3Space_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalarFirstAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalarSecondAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVectorFirstAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVectorSecondAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetLeftAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetRightAdd
local instance sourceJetLeftGroup :
    NormedAddCommGroup ((Matrix I I ℝ × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) × E) := inferInstance
local instance sourceJetLeftSpace :
    NormedSpace ℝ ((Matrix I I ℝ × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) × E) := inferInstance
local instance sourceJetRightGroup :
    NormedAddCommGroup (((E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) × (E →L[ℝ] ℝ)) := inferInstance
local instance sourceJetRightSpace :
    NormedSpace ℝ (((E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) × (E →L[ℝ] ℝ)) := inferInstance

local instance sourceJetFullGroup : NormedAddCommGroup (FirstFieldJet I) := inferInstance
local instance sourceJetFullSpace : NormedSpace ℝ (FirstFieldJet I) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceExpression
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! An explicit lower-jet expression for the twice differentiated source. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
attribute [local instance] OAI.Analysis.PDE.Dirichlet.secondSourceCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.secondSourceCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector2Space
local instance sourceExprVector3Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceExprVector3Space_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFirstSpace
local instance sourceExprFirstDualGroup : NormedAddCommGroup (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
local instance sourceExprFirstDualSpace : NormedSpace ℝ (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedSpace

attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprRestGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprRestSpace
local instance sourceExprFullGroup : NormedAddCommGroup (SecondFieldSourceJet I) := inferInstance
local instance sourceExprFullSpace : NormedSpace ℝ (SecondFieldSourceJet I) := inferInstance

def secondFieldExpression (z : SecondFieldSourceJet I) : ℝ :=
  fderiv ℝ firstFieldExpression z.1.1 z.1.2 + fieldCommutatorExpression z.1.1 z.2

def secondFieldRestJet (A : E → Matrix I I ℝ) (u : E → ℝ) (S : E → E)
    (x : E) : SecondFieldRestJet I :=
  ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x, fderiv ℝ A x),
    (S x, (fderiv ℝ S x, fderiv ℝ (fderiv ℝ S) x)))

def secondFieldSourceJet (A : E → Matrix I I ℝ) (u f : E → ℝ)
    (T S : E → E) (x : E) : SecondFieldSourceJet I :=
  ((firstFieldJet A u f T x, firstFieldJetDifferential A u f T x (S x)),
    secondFieldRestJet A u S x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ParameterJets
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

attribute [local instance] OAI.Analysis.PDE.Dirichlet.parameterJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.parameterJetFirstSpace
local instance parameterJetSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance parameterJetSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
def jetValueEvaluation (x : K) : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).comp
    (OAI.Analysis.Normed.Function.Holder.C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_DifferentiatedEquation
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.linearizedFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.linearizedFirstSpace
local instance linearizedSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NonlinearParameterJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

attribute [local instance] linearizedFirstGroup linearizedFirstSpace
  linearizedSecondGroup linearizedSecondSpace

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def spatialHessianRestriction (i : E →L[ℝ] W) :
    (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E W (E →L[ℝ] ℝ)).flip i).comp
    ((ContinuousLinearMap.compL ℝ W (W →L[ℝ] ℝ) (E →L[ℝ] ℝ))
      (spatialGradientRestriction i))

@[simp] theorem spatialHessianRestriction_apply (i : E →L[ℝ] W)
    (A : W →L[ℝ] W →L[ℝ] ℝ) (v w : E) :
    spatialHessianRestriction i A v w = A (i v) (i w) := rfl

/-- Retain the parameter and spatial base points and restrict the genuine
gradient and Hessian to the spatial directions. W may already be a
Euclidean reindexing of the parameter-space product. -/
def parameterJetProjection (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W) :
    NonlinearJet W →L[ℝ] (Z × NonlinearJet E) :=
  let point : NonlinearJet W →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W (W →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ))
  let gradient : NonlinearJet W →L[ℝ] (W →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ W (W →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ))
  let hessian : NonlinearJet W →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
    ContinuousLinearMap.snd ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ)
  (p.comp point).prod (((q.comp point).prod
    ((spatialGradientRestriction i).comp gradient)).prod
      ((spatialHessianRestriction i).comp hessian))

@[simp] theorem parameterJetProjection_apply
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W) (j : NonlinearJet W) :
    parameterJetProjection p q i j =
      (p j.1.1, ((q j.1.1, spatialGradientRestriction i j.1.2),
        spatialHessianRestriction i j.2)) := rfl

def parameterResidual (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) : NonlinearJet W → ℝ :=
  F ∘ parameterJetProjection p q i

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_HolderPeriodicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {α : ℝ} {r : E → ℝ}

omit [Fintype ι] in
theorem holder_periodic_of_actual
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) (f : E → F) (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)) := by
  apply holder_periodic_of_value_eq e b hr T
  intro x y l hy
  rw [hT,hT,hy]
  exact hf x l

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_MooreResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "V" => CoordinateSpace n 4
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
local notation "PhysBilin" => V →L[ℝ] V →L[ℝ] ℝ
local notation "ChartSecond" => V →L[ℝ] V →L[ℝ] E

/-- The actual physical quaternionic Hessian reconstructed from chart jets.
The chart space may use a different finite coordinate index from the physical
four-slot space, so no silent coordinate identification is needed. -/
def mooreChartMatrix (Bg : PhysBilin) (J : V →L[ℝ] E) (T : ChartSecond)
    (p : E →L[ℝ] ℝ) (B : Bilin) : Matrix (Fin n) (Fin n) Q :=
  OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦
    Bg (coordinateVector i) (coordinateVector j) +
      (B (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))))

def mooreChartResidual (Bg : E → PhysBilin) (J : E → V →L[ℝ] E)
    (T : E → ChartSecond) (load : E → ℝ) (p : NonlinearJet E) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2) - load p.1.1

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NonlinearParameterMoore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

attribute [local instance] linearizedFirstGroup linearizedFirstSpace
  linearizedSecondGroup linearizedSecondSpace
attribute [local instance] residualFirstGroup residualFirstSpace
  residualSecondGroup residualSecondSpace

variable {n : ℕ} {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "V" => CoordinateSpace n 4
local notation "PhysBilin" => V →L[ℝ] V →L[ℝ] ℝ
local notation "ChartSecond" => V →L[ℝ] V →L[ℝ] E

/-- The actual Moore residual with external parameters. Only the spatial
two-jet is passed to the quaternionic Hessian reconstruction. -/
def parameterMooreResidual (Bg : Z × E → PhysBilin)
    (J : Z × E → V →L[ℝ] E) (T : Z × E → ChartSecond)
    (load : Z × E → ℝ) (p : Z × NonlinearJet E) : ℝ :=
  mooreChartResidual (fun x => Bg (p.1,x)) (fun x => J (p.1,x))
    (fun x => T (p.1,x)) (fun x => load (p.1,x)) p.2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_HigherBootstrap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def iteratedConstantDirectional (f : E → ℝ) : List E → E → ℝ
  | [] => f
  | v :: vs => iteratedConstantDirectional (constantDirectional f v) vs

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_InverseJets
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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

def inverseJacobian (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E :=
  fderiv ℝ (inverseFamily Φ p.1) (Φ p)

omit [NormedSpace ℝ E] in
theorem inverseFamily_equivariant {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    inverseFamily Φ t (x + v) = inverseFamily Φ t x + v := by
  apply hb.injective
  change Φ (t, inverseFamily Φ t (x + v)) = Φ (t, inverseFamily Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm

theorem inverseJacobian_periodic {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    inverseJacobian Φ (t, x + v) = inverseJacobian Φ (t, x) := by
  change fderiv ℝ (inverseFamily Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact fderiv_equivariant v v (inverseFamily_equivariant t hb v hp) _

theorem inverseHessian_periodic {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    inverseHessian Φ (t, x + v) = inverseHessian Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (inverseFamily Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply fderiv_equivariant v 0
  intro y
  rw [add_zero]
  exact fderiv_equivariant v v (inverseFamily_equivariant t hb v hp) y

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

def periodicPerturbation (L : T →+ E) (h : E → E) (x : E) : E :=
  x + OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L h x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_InteriorRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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

attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularityFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularityFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.interiorRegularitySecondGroup
local instance interiorRegularitySecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Fields
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

/-- Hölder-valued coefficients of a boundary-preserving coordinate change.
The background Hessian is evaluated at the changed point, while all unknown
jets will be evaluated at the original point. -/
structure DeformationFields (r : E → ℝ) (α : ℝ) (U : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) where
  jacobian : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (jacobian t) x = OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t,x)
  curvature_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (curvature t) x = OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t,x)
  background_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (background t) x =
    fderiv ℝ (fderiv ℝ B₀) (Φ (t,x))
  source_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (source t) x = f (Φ (t,x))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Periodic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

structure PeriodicDeformationFields (r : E → ℝ) (α : ℝ) (I : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  fields : DeformationFields r α I Φ B₀ f
  background_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.background t)))
  jacobian_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.jacobian t)))
  curvature_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.curvature t)))
  source_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.source t)))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_DerivativeShift
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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

local instance shiftFirstGroup : NormedAddCommGroup (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftFirstSpace_rb0451b_1 : NormedSpace ℝ (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftSecondGroup_rb0451b_1 : NormedAddCommGroup
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftSecondSpace_rb0451b_1 : NormedSpace ℝ
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftC2AddZeroClass : AddZeroClass H := inferInstance
local instance shiftC2Module : Module ℝ H := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Hessian
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance deformationHessianDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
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

local instance geometricIFTDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance geometricIFTDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance geometricIFTSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricIFTSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricIFTC2Module : Module ℝ H := inferInstance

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

local instance smoothDataDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance smoothDataDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance smoothDataSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_Base
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α

local instance parameterBaseDualGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterBaseDualSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterBaseSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterBaseSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterBaseEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance parameterBaseEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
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

local instance parameterIFTDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterIFTDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondGroup_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondSpace_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterIFTC2Module : Module ℝ H := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HolderActions
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFourthGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFourthSpace
def holderAction₂ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα A a) b

def holderAction₃ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderAction₂ hα A a b) c

def holderAction₄ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderAction₃ hα A a b c) d

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_CompositionHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Space
local instance fourthComposeScalar4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance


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

open OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor1Space
local instance fourthComposeTensor2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor2Space
local instance fourthComposeTensor3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance


end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_DoubleHolder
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
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleHolder2Space
local instance doubleHolder3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

local instance doubleHolder4Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder4Space_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- A norm bound on the actual Hessian of a twice-field derivative. -/
def HasDoubleFieldHolderBound (K : Set E) (α : ℝ) (u : E → ℝ)
    (T W : E → E) (M : ℝ) : Prop :=
  ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
      fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) ∧ ‖H‖ ≤ M

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Uniform_DoubleFields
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

/-- The uniform consequence of solving the twice-tangential linearized
Dirichlet equation. Its conclusion is about actual derivative fields. -/
def UniformPeriodicDoubleFieldBounds (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (α : ℝ) (u : Z → E → ℝ) : Prop :=
  ∀ T W : E → E, ContDiff ℝ ∞ T → ContDiff ℝ ∞ W →
    LatticePeriodic e lat T → LatticePeriodic e lat W →
    (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    ∃ M > 0, ∀ z, OAI.Analysis.PDE.Elliptic.HasDoubleFieldHolderBound {x | r x ≤ 0} α (u z) T W M

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed1Space
local instance fourthFixed2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed2Space
local instance fourthFixed3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource1Space
local instance fourthSource2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSource2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSource3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSource3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

variable {X : Type*} [MetricSpace X] {α : ℝ}

/-- The chart drift acting on a twice-coordinate derivative uses only
the third jet, not a fourth derivative of the solution. -/
def holderDoubleDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (v w : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  holderEvaluate (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D V) w) v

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance fourthOperator1Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthOperator1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthOperator2Group
local instance fourthOperator2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

@[instance_reducible]
def fourthPullHolderNorm (X F : Type*) [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPull1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPull1Space
local instance fourthPull2Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPull2Space
local instance fourthPull3Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Space_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Group_rb0451b_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Space_rb0451b_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap4Space
local instance fourthPullMap4Norm {S : Set E} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α) := fourthPullHolderNorm _ _ α

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_EuclideanCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodic cells in Euclidean spaces with an arbitrary finite coordinate index. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

def CompatibleCellFaces {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        r ((euclideanCoordinates c).symm (i.insertNth (a i) y)) ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_MovingFiberSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth dependence of actual moving-fiber integrals.  The fixed-domain
formula is proved by the real Jacobian change of variables, not assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff Topology

def physicalParameterDomain (d : ℕ) (a : ℝ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | Real.sqrt 2 • p.1 + a • p.2 none ≠ 0 ∧
    OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0}

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Periodic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of actual periodic-cell physical fiber integrals. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

def periodicPhysicalFiberIntegral {E : Type} {d k : ℕ}
    (a : ℝ) (τ : E → ℂ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (z : E) : ℝ :=
  ∫ x in Icc (0 : Fin k → ℝ) 1,
    ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ z) q < 0}, f ((z, x), q)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ProductVolume
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Volume-preserving real/complex separation of the three spatial slots. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory
open scoped ContDiff

def spatialRealComplexEmbeddingLinear (ι : Type*) [Fintype ι] :
    ((ι → ℝ) × (ι → ℂ)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 3) where
  toFun p := spatialRealComplexEmbedding ι p.1 p.2
  map_add' p q := by
    ext ⟨i, j⟩
    simp only [PiLp.add_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> rfl
  map_smul' c p := by
    ext ⟨i, j⟩
    simp only [PiLp.smul_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> simp

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ActualSmooth
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the actual combined energy in the original three real
extended-time coordinates, with ordinary Euclidean fiber volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

def energyTimeInjectionLinear (n s : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun := timeInjection n s
  map_add' x y := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]
  map_smul' c x := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_JointExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Joint-in-time smooth localization of the rational physical defining
function on any compact set of admissible complex times. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current
open scoped Topology ContDiff

def physicalJointSublevel {d : ℕ} (a : ℝ) (T : Set ℂ) :
    Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2 ≤ 0}

def physicalJointRegularDomain (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2 none ≠ 0}

end OAI.Analysis.PDE.Green
end
end


