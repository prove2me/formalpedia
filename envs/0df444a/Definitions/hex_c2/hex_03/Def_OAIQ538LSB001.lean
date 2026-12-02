-- Prove2me | Definitions.hex_c2.hex_03.Def_OAIQ538LSB001
-- name    : OAIQ538LSB001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:11:24.570161+00:00
-- url     : https://prove2.me/theorems/c203a89b-d456-5754-8e6a-671d9a019ee8
-- title:
--   Definitions bundle OAIQ538LSB001 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 553 declarations of OpenAI's Lean: 409 definitions, 3 inductive types or structures, 2 instances and 139 theorems. The definitions and types are `OAI.Analysis.Fourier.WavePackets.allScalesCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.amplitudeCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.amplitudeCountCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.amplitudePiece`, `OAI.Analysis.Fourier.WavePackets.amplitudeTruncation`, `OAI.Analysis.Fourier.WavePackets.angularGridBump`, `OAI.Analysis.Fourier.WavePackets.angularGridCenter`, `OAI.Analysis.Fourier.WavePackets.angularGridProduct`, `OAI.Analysis.Fourier.WavePackets.angularGridSize`, `OAI.Analysis.Fourier.WavePackets.assemblyCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.bernsteinCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.complexConvolution`, `OAI.Analysis.Fourier.WavePackets.coordinateCube`, `OAI.Analysis.Fourier.WavePackets.cubeAssembly`, `OAI.Analysis.Fourier.WavePackets.finiteFourierCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.frequencyBox`, `OAI.Analysis.Fourier.WavePackets.homogeneityCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions`, `OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_1`, `OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_2`, `OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_3`, `OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_4`, `OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_5`, `OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions`, `OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_1`, `OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealMatrixQuaternion_solutions`, `OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealMatrixQuaternion_solutions_1`, `OAI.Analysis.Fourier.WavePackets.integerLattice`, `OAI.Analysis.Fourier.WavePackets.jointAmplitude`, `OAI.Analysis.Fourier.WavePackets.jointAmplitudeStep`, `OAI.Analysis.Fourier.WavePackets.jointWaveSlope`, `OAI.Analysis.Fourier.WavePackets.latticeFourierSample`, `OAI.Analysis.Fourier.WavePackets.localSpacetimeMeasure`, `OAI.Analysis.Fourier.WavePackets.logarithmicSectorWidth`, `OAI.Analysis.Fourier.WavePackets.nearestCube`, `OAI.Analysis.Fourier.WavePackets.normalizedCriticalCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.parameterLatticeSplit`, `OAI.Analysis.Fourier.WavePackets.periodicKernelCircleMeasureSpace`, `OAI.Analysis.Fourier.WavePackets.periodicSchwartzKernel`, `OAI.Analysis.Fourier.WavePackets.periodicSchwartzSymbol` and 372 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `Fourier_WavePackets_AllScales`, `Fourier_WavePackets_Amplitude`, `Fourier_WavePackets_AmplitudeCount`, `Fourier_WavePackets_AngularGrid`, `Fourier_WavePackets_Assembly`, `Fourier_WavePackets_Bernstein`, `Fourier_WavePackets_Euclidean`, `Fourier_WavePackets_Far`, `Fourier_WavePackets_FiniteFourier`, `Fourier_WavePackets_Homogeneity`, `Fourier_WavePackets_KernelIdentity`, `Fourier_WavePackets_Local`, `Fourier_WavePackets_Localization`, `Fourier_WavePackets_Lp`, `Fourier_WavePackets_NormalizedCritical`, `Fourier_WavePackets_Oscillatory`, `Fourier_WavePackets_Packet_Coefficients`, `Fourier_WavePackets_Packet_FixedData`, `Fourier_WavePackets_ParameterExtension`, `Fourier_WavePackets_Periodic`, `Fourier_WavePackets_PeriodicKernel`, `Fourier_WavePackets_Periodization`, `Fourier_WavePackets_Poisson`, `Fourier_WavePackets_Preprojection`, `Fourier_WavePackets_RestrictedSector`, `Fourier_WavePackets_SectorAssembly`, `Fourier_WavePackets_SectorFromPDE`, `Fourier_WavePackets_SectorMultiplier`, `Fourier_WavePackets_SectorScale`, `Fourier_WavePackets_Uniform`, `Fourier_WavePackets_Young`, `Moore_Basic`, `Moore_Form`, `Moore_Inverse`, `Moore_Monotone`, `Moore_Normalize`, `Moore_ODE`, `Moore_Outer`, `Moore_Positive`, `Moore_PositiveInverse`, `Normed_Function_Holder_Banach`, `Normed_Function_Holder_Boundary_ChartJets`, `Normed_Function_Holder_Boundary_Gradient_Boundary`, `Normed_Function_Holder_Boundary_Gradient_Global`, `Normed_Function_Holder_Boundary_Gradient_Interior`, `Normed_Function_Holder_Boundary_Gradient_Local`, `Normed_Function_Holder_Boundary_Gradient_Periodic`, `Normed_Function_Holder_Boundary_Gradient_Periodicity`, `Normed_Function_Holder_Boundary_LowerJetHolder`, `Normed_Function_Holder_C2HolderDirichlet`, `Normed_Function_Holder_C2HolderExt`, `Normed_Function_Holder_C2HolderIsometry`, `Normed_Function_Holder_C2HolderJointBase`, `Normed_Function_Holder_C2HolderJointClosed`, `Normed_Function_Holder_C2HolderJointExtension`, `Normed_Function_Holder_C2HolderJointLinear`, `Normed_Function_Holder_C2HolderJointWithinLinear`, `Normed_Function_Holder_C2HolderPeriodicity`, `Normed_Function_Holder_C2HolderStrongLimit`, `Normed_Function_Holder_DirichletFourthSourceHolder`, `Normed_Function_Holder_ScalarExtension`, `Normed_Function_Holder_SmoothPeriodicExtensionJets`, `Normed_Function_Sobolev_HalfspaceCutoff`, `Normed_Function_Sobolev_HalfspaceTestGeometry`, `Normed_Function_Sobolev_Reflection_Extension`, `Normed_Function_Sobolev_Reflection_Map`, `Normed_Function_Sobolev_Reflection_Support`, `Normed_Function_Sobolev_Reflection_Test`, `Normed_Operator_ClosedSubspace_Smooth`, `PDE_Concentration_CorrectedEnergy`, `PDE_Concentration_Current`, `PDE_Concentration_CurrentTransform`, `PDE_Concentration_EscapeBarrier`, `PDE_Concentration_FiniteSector`, `PDE_Concentration_FourierMultiplier`, `PDE_Concentration_GaussianJets`, `PDE_Concentration_GaussianKernel`, `PDE_Concentration_GaussianPhase`, `PDE_Concentration_InverseGaussian`, `PDE_Concentration_Kernel`, `PDE_Concentration_LargeBackground`, `PDE_Concentration_LocalLatticeExtension`, `PDE_Concentration_LogarithmicScale`, `PDE_Concentration_MeanKernel`, `PDE_Concentration_Packet_Error`, `PDE_Concentration_Packet_Multiplier`, `PDE_Concentration_Packet_Solution`, `PDE_Concentration_PatchVolume`, `PDE_Concentration_PeriodicMixed`, `PDE_Concentration_PeriodicNorm`, `PDE_Concentration_Physical_LatticeCurrent`, `PDE_Concentration_Piola`, `PDE_Concentration_ProjectedSector`, `PDE_Concentration_RadialBarrier`, `PDE_Concentration_RadialComparison`, `PDE_Concentration_RegularizedDensity`, `PDE_Concentration_SectorNormBound`, `PDE_Concentration_SpatialL2`, `PDE_Concentration_TimeWeight`, `PDE_Concentration_TorusCoordinates`, `PDE_Concentration_TorusPacket`, `PDE_Concentration_WeightedAverage`, `PDE_Dirichlet_AffineField`, `PDE_Dirichlet_Boundary_Normal`, `PDE_Dirichlet_Boundary_UniformInverse`, `PDE_Dirichlet_CalculusJointChartAlgebra`, `PDE_Dirichlet_Closed_C2Regularity`, `PDE_Dirichlet_Closed_DerivativeTrace`, `PDE_Dirichlet_Closed_FourthLimit`, `PDE_Dirichlet_Closed_FourthRegularity`, `PDE_Dirichlet_Closed_HigherRegularity`, `PDE_Dirichlet_Closed_ThirdLimit`, `PDE_Dirichlet_CoefficientExtension`, `PDE_Dirichlet_ComparisonLocal`, `PDE_Dirichlet_CoordinateTransport`, `PDE_Dirichlet_DensityPath`, `PDE_Dirichlet_Derivative`, `PDE_Dirichlet_Fourth_CoefficientJet`, `PDE_Dirichlet_Fourth_Density`, `PDE_Dirichlet_Fourth_Equation`, `PDE_Dirichlet_Fourth_FieldBackground`, `PDE_Dirichlet_Fourth_FieldData`, `PDE_Dirichlet_Fourth_FieldEquation`, `PDE_Dirichlet_Fourth_Limit`, `PDE_Dirichlet_Fourth_SourceBound`, `PDE_Dirichlet_Fourth_SourceExpression`, `PDE_Dirichlet_Fourth_SourceJet`, `PDE_Dirichlet_Hessian`, `PDE_Dirichlet_L2Coefficient`, `PDE_Dirichlet_LatticeCell`, `PDE_Dirichlet_Maximum`, `PDE_Dirichlet_Moore_Flux`, `PDE_Dirichlet_NormalRemainder`, `PDE_Dirichlet_Periodic_Calculus`, `PDE_Dirichlet_Periodic_Chart_LocalizationAlgebra`, `PDE_Dirichlet_Periodic_Chart_LocalizationJets`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformInterior`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformInteriorJets`, `PDE_Dirichlet_Periodic_Chart_LocalizationUniformLinear`, `PDE_Dirichlet_Periodic_Chart_SchauderReturnBounds`, `PDE_Dirichlet_Periodic_Maximum`, `PDE_Dirichlet_Periodic_Representatives`, `PDE_Dirichlet_Rough_Boundary_ClosedExtraction`, `PDE_Dirichlet_Rough_Boundary_CurveTangents`, `PDE_Dirichlet_Rough_Boundary_DifferentiatedEquation`, `PDE_Dirichlet_Rough_Boundary_HalfballBootstrap`, `PDE_Dirichlet_Rough_Boundary_HigherBootstrap`, `PDE_Dirichlet_Rough_Boundary_InverseJets`, `PDE_Dirichlet_Rough_Boundary_NormalClosedJet`, `PDE_Dirichlet_Rough_Boundary_NormalJet`, `PDE_Dirichlet_Rough_Boundary_Shift`, `PDE_Dirichlet_Rough_Boundary_ShiftGeometry`, `PDE_Dirichlet_Rough_Boundary_TangentExtraction`, `PDE_Dirichlet_Rough_FixedDomainBootstrap`, `PDE_Dirichlet_Rough_FixedDomainSmooth`, `PDE_Dirichlet_Rough_GeometricCurves`, `PDE_Dirichlet_Rough_InteriorRegularity`, `PDE_Dirichlet_Rough_Joint_ParameterExtraction`, `PDE_Dirichlet_Rough_Parameter_GeometricFamilies`, `PDE_Dirichlet_Rough_Parameter_JetExtraction`, `PDE_Dirichlet_Rough_Parameter_Regularity`, `PDE_Dirichlet_SchauderIsometry`, `PDE_Dirichlet_Translation`, `PDE_Dirichlet_VariationalEnergy`, `PDE_Elliptic_Boundary_FieldCalculus`, `PDE_Elliptic_Boundary_Fourth_DoubleHolder`, `PDE_Elliptic_Boundary_LocalExtension`, `PDE_Elliptic_TraceCoercivity`, `PDE_Elliptic_TraceDual`, `PDE_Energy_Comparison`, `PDE_Green_BoxGreen`, `PDE_Green_Cutoff`, `PDE_Green_FiberCoordinates`, `PDE_Green_GreenOperator`, `PDE_Green_GreenReal`, `PDE_Green_InteriorCutoff`, `PDE_Green_LocalExtension`, `PDE_Green_NormalCutoff`, `PDE_Green_Physical_CellGeometry`, `PDE_Green_Physical_Coordinates`, `PDE_Green_Physical_Cutoff`, `PDE_Green_Physical_LocalizedCutoff`, `PDE_Green_QuantitativeCutoff`, `PDE_Green_SmallFlux`, `PDE_Green_TangentialFlux`, `PDE_Green_TimeTest`, `PDE_Schauder_Boundary_Jet_LiftFirst`, `PDE_Schauder_Boundary_Jet_LiftGeometry`, `PDE_Schauder_Boundary_Jet_LiftRegularization`, `PDE_Schauder_Calculus_Boundary_JetTransform`, `PDE_Schauder_Calculus_Boundary_Reflection`, `PDE_Schauder_Calculus_Schauder_Congruence`, `PDE_Schauder_Calculus_Schauder_Cutoff`, `PDE_Schauder_Calculus_Schauder_CutoffForcing`, `PDE_Variational_CellL2`, `PDE_Variational_WeakGradient`, `PDE_Weak_CalculusWeakDifference`, `PDE_Weak_PeriodicDirichletSublevel`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ538LSB006`, `OAIQ538LSB007` and `OAIQ538LSB013`; the statements `OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_tangential_thirds` and `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_third_holder`; the proofs of `OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_tangential_thirds` and `OAI.Analysis.PDE.Elliptic.exists_inverse_chart_third_holder`.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory at commit 3344da5

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
-- module Solutions.OAIQ538LS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Oscillatory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Integration by parts for the oscillatory kernels in `sections/transfer.tex`.
The derivative and integrability hypotheses below are the explicit analytic
conditions to be checked for each amplitude; the identities themselves are proved.
-/

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Uniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

section JointAmplitudes

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)

noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)

end JointAmplitudes

section WaveParameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def waveParameterDomain : Set (E × ℝ) :=
  {p | (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10}

noncomputable def jointWaveSlope (q : (E × ℝ) × E) : ℝ :=
  ‖q.1.1‖ ^ 2 - q.1.2 * (⟪q.2, q.1.1⟫ / ‖q.2‖)

end WaveParameters

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Young
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal NNReal

section Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

/-- Complex convolution, written explicitly to expose the operator used by
the Euclidean transfer argument. -/
noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ

end Convolution

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- The standard integer lattice, realized as a discrete submodule of
Euclidean space so that lattice summation uses its Euclidean norm. -/
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

instance instDiscreteTopologySubtypeEuclideanSpaceRealFinMemSubmoduleIntIntegerLattice (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

instance instIsZLatticeRealEuclideanSpaceFinIntegerLattice (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi

/-- The centered cube with coordinate radius `r`. -/
def coordinateCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ r}

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff ENNReal

section Periodization

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- The local space-time measure on the unit cube and time interval `[1,2]`. -/
noncomputable def localSpacetimeMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (μ.restrict (coordinateCube n (1 / 2)))

end Periodization

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Periodic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Homogeneity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

local instance homogeneityCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Poisson
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_1_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_1_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

/-- Fourier transform samples in the convention with the character `exp(-2π i k·x)`. -/
noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_KernelIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform

noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ

theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left

theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)

/-- The Schwartz symbol expressed in the unit-torus dual coordinate. -/
noncomputable def periodicSchwartzSymbol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Localization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_2 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_2_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_2_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
/-- Representatives in the centered unit cube, scaled to the physical side-100 torus. -/
noncomputable def torusInput {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : UnitAddTorus (Fin n)) : F :=
  f ((100 : ℝ) • WithLp.toLp 2
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val)

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Lp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory UnitAddTorus
open scoped ENNReal ContDiff

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_3 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_3_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_3_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def periodicSpacetimeMeasure (n : ℕ) : Measure (ℝ × UnitAddTorus (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Assembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_4 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_4_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_4_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊X i + 1 / 2⌋

noncomputable def cubeAssembly {n : ℕ}
    (v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ := v (nearestCube q.2) q

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Far
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable def spatialTailWeight {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖X‖) ^ (-(n + 1 : ℝ))

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Euclidean
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_5 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff

/-- A smooth cardinal partition function, supported on `[-1,1]`.
Its translates telescope, so normalization introduces no scale-dependent
denominator. -/
def angularGridBump (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x

/-- Tensor-product grid bump. We keep the coordinates as a finite real
product so that chart rescalings can be inserted by composition. -/
def angularGridProduct {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, angularGridBump (x i)

def angularGridSize (R γ : ℝ) : ℕ := ⌈R / γ⌉₊

def angularGridCenter {d : ℕ} (R γ : ℝ)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) : ℝ :=
  γ * ((k i : ℕ) - (angularGridSize R γ : ℝ))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PeriodicKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

noncomputable local instance periodicKernelCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance periodicKernelCircleHaar_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicKernelCircleProbability_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusRepresentative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x).val

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorMultiplier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff

noncomputable local instance sectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance sectorCircleHaar_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorCircleProbability_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance sectorTorusNegInvariant_r7c4be1_1 (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => Measure.measurePreserving_neg volume)).map_eq
noncomputable def periodicSchwartzKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  𝓕⁻ (periodicSchwartzSymbol hs hφ hz hh T)

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Maximum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- The second derivative test in the form used by the elliptic comparison principle. -/
theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  have htaylor (x : ℝ) : taylorWithinEval f 2 univ a x =
      f a + (x - a) ^ 2 / 2 * deriv (deriv f) a := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      hmax.deriv_eq_zero]
    ring_nf
    simp
  have hlim := (taylor_isLittleO_univ (x₀ := a) hf).tendsto_div_nhds_zero
  have hlim' : Tendsto (fun x ↦ (f x - f a) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / 2)) := by
    have hadd := (hlim.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).add_const
      (deriv (deriv f) a / 2)
    simp only [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [htaylor]
    field_simp
    ring
  have hle : ∀ᶠ x in 𝓝[≠] a, (f x - f a) / (x - a) ^ 2 ≤ 0 := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)
  have h := le_of_tendsto hlim' hle
  linarith

/-- At a local maximum the genuine Fréchet Hessian is negative semidefinite. -/
theorem hessian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgd : deriv g = fun t ↦ fderiv ℝ f (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hh := hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using HasDerivAt.clm_apply hh (hasDerivAt_const 0 v)
  have hgcont : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinecont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hlinet : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hlinecont.tendsto 0
  have hmaxg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 0, g t ≤ g 0
    simpa [g] using hlinet.eventually hmax
  have h := second_deriv_nonpos_of_localMax hgcont hmaxg
  rw [hgd, hsecond.deriv] at h
  exact h

/-- A nonnegative weighted sum of second directional derivatives. -/
def ellipticValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, a x i * ((fderiv ℝ (fderiv ℝ f) x (v x i)) (v x i))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open scoped Matrix

/-- The genuine second-derivative product rule, evaluated on two real directions. -/
theorem hessian_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x v) w =
      f x * (fderiv ℝ (fderiv ℝ g) x v) w +
      g x * (fderiv ℝ (fderiv ℝ f) x v) w +
      fderiv ℝ f x v * fderiv ℝ g x w + fderiv ℝ g x v * fderiv ℝ f x w := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y * g y) =
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    funext y
    exact fderiv_fun_mul (hf₁ y) (hg₁ y)
  have hD₂ := ((hf₁ x).hasFDerivAt.smul (hg₂ x).hasFDerivAt).add
    ((hg₁ x).hasFDerivAt.smul (hf₂ x).hasFDerivAt)
  have hD₂' := hD₂.fderiv
  simp only [Pi.add_def, Pi.smul_apply'] at hD₂'
  rw [hD, hD₂']
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Moore_ODE
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity propagation for the scalar differential equation used by the
Moore determinant on a positive matrix segment. -/

namespace OAI.LinearAlgebra.Moore

open Set

theorem positive_of_scalar_linear_ode {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (c t * f t) t)
    (h0 : 0 < f 0) : 0 < f 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    let g : ℝ → ℝ := fun s ↦ f (t - s)
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hg : ContinuousOn g (Icc 0 t) :=
      hfc.comp (continuous_const.sub continuous_id).continuousOn hmem
    have hg' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt g (-(c (t - s) * f (t - s))) (Ici s) s := by
      intro s hs
      have hd := (hf (t - s) (hmem s ⟨hs.1, hs.2.le⟩)).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert! hd.hasDerivWithinAt using 1
      all_goals try with_reducible_and_instances rfl
      simp
    have hb : ∀ s ∈ Ico 0 t, ‖-(c (t - s) * f (t - s))‖ ≤ C * ‖g s‖ := by
      intro s hs
      simpa only [norm_neg, norm_mul, g] using
        mul_le_mul_of_nonneg_right (hC (t - s) (hmem s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg (f (t - s)))
    have hzall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hg'
      (show g 0 = 0 by simpa [g] using hz) hb
    have hz0 := hzall t ⟨ht.1, le_rfl⟩
    simp only [g, sub_self] at hz0
    linarith
  by_contra hn
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hfc
    (show 0 ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hn, h0.le⟩)
  exact hne t ht hft

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
The faithful complex representation needed for a signed Moore determinant.
The representation is algebraic in arbitrary matrix dimension. The intended
determinant is the Pfaffian of the associated complex skew-symmetric matrix,
not a nonnegative root of its ordinary determinant.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- A complex bilinear form viewed as a two-variable multilinear map. -/
def pairingMultilinear {I : Type*} [Fintype I] (M : Matrix I I ℂ) :
    MultilinearMap ℂ (fun _ : Fin 2 => I → ℂ) ℂ :=
  MultilinearMap.mk' (fun v => v 0 ⬝ᵥ (M *ᵥ v 1))
    (by
      intro v i x y
      fin_cases i <;>
        simp [Function.update, add_dotProduct, dotProduct_add, Matrix.mulVec_add])
    (by
      intro v i c x
      fin_cases i <;>
        simp [Function.update, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul])

/-- Product of the `n` paired bilinear evaluations, before antisymmetrization. -/
def pairProduct (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n × Fin 2 => (Fin n × Fin 2) → ℂ) ℂ :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compMultilinearMap
    (fun _ => pairingMultilinear M)).domDomCongr (Equiv.sigmaEquivProd (Fin n) (Fin 2)))

theorem pairProduct_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pairProduct n M v = ∏ i : Fin n, v (i, 0) ⬝ᵥ (M *ᵥ v (i, 1)) := by
  rfl

/-- The normalized alternating form whose evaluation on the standard basis
is the Pfaffian. This supplies the route to general congruence invariance. -/
noncomputable def pfaffianAlternating (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ • (pairProduct n M).alternatization

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Normalize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normalization of the Pfaffian on a standard symplectic matrix. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

def pairPermutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => τ) * Equiv.prodCongrRight ρ

theorem pairPermutation_apply (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) (i : Fin n) (a : Fin 2) :
    pairPermutation n τ ρ (i, a) = (τ i, ρ i a) := by
  rfl

theorem pairPermutation_sign (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (pairPermutation n τ ρ) = ∏ i, Equiv.Perm.sign (ρ i) := by
  rw [pairPermutation, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]

theorem pairPermutation_injective (n : ℕ) : Function.Injective
    (fun p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)) =>
      pairPermutation n p.1 p.2) := by
  intro ⟨τ, ρ⟩ ⟨τ', ρ'⟩ h
  have ht : τ = τ' := by
    apply Equiv.ext
    intro i
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, 0)).1) h
  have hr : ρ = ρ' := by
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, a)).2) h
  exact Prod.ext ht hr

def PreservesPairs (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2)) : Prop :=
  ∀ i : Fin n, (σ (i, 0)).1 = (σ (i, 1)).1

theorem pairPermutation_preserves (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : PreservesPairs n (pairPermutation n τ ρ) := by
  intro i
  rfl

theorem exists_pairPermutation (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2))
    (hσ : PreservesPairs n σ) :
    ∃ (τ : Equiv.Perm (Fin n)) (ρ : Fin n → Equiv.Perm (Fin 2)),
      pairPermutation n τ ρ = σ := by
  have hf (i : Fin n) (a : Fin 2) : (σ (i, a)).1 = (σ (i, 0)).1 := by
    fin_cases a
    · rfl
    · exact (hσ i).symm
  have hinj (i : Fin n) : Function.Injective (fun a : Fin 2 => (σ (i, a)).2) := by
    intro a b hab
    have he : σ (i, a) = σ (i, b) := Prod.ext ((hf i a).trans (hf i b).symm) hab
    exact congrArg Prod.snd (σ.injective he)
  let ρ : Fin n → Equiv.Perm (Fin 2) := fun i =>
    Equiv.ofBijective (fun a : Fin 2 => (σ (i, a)).2) ((Finite.injective_iff_bijective).mp (hinj i))
  have hτ : Function.Injective (fun i : Fin n => (σ (i, 0)).1) := by
    intro i j hij
    obtain ⟨b, hb⟩ := (ρ j).surjective ((σ (i, 0)).2)
    have he : σ (i, 0) = σ (j, b) := Prod.ext (hij.trans (hf j b).symm) hb.symm
    exact congrArg Prod.fst (σ.injective he)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n => (σ (i, 0)).1) ((Finite.injective_iff_bijective).mp hτ)
  refine ⟨τ, ρ, ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  apply Prod.ext
  · exact (hf i a).symm
  · rfl

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Infinitesimal congruence and inverse linearization of the Moore determinant. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

noncomputable def complexDetDifferential {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i

theorem hasDerivAt_complexDet_path {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) (complexDetDifferential (M t) N) t := by
  simp only [Matrix.det_apply', complexDetDifferential]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h (σ i) i))

theorem complexDetDifferential_one {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) : complexDetDifferential 1 N = N.trace := by
  classical
  have hex (σ : Equiv.Perm I) (hσ : σ ≠ 1) (i : I) :
      ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra h
    push Not at h
    apply hσ
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      · exact σ.injective (h (σ i) hi)
    · exact h j hj
  unfold complexDetDifferential
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace, Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := hex σ hσ i
    have hp : (∏ l ∈ Finset.univ.erase i, (1 : Matrix I I ℂ) (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      simp [hj]
    rw [hp, zero_mul]
  · simp

theorem hasDerivAt_complexDet_identity {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ) (hM : M t = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) N.trace t := by
  have hd := hasDerivAt_complexDet_path M N t h
  rw [hM, complexDetDifferential_one] at hd
  exact hd

theorem hasDerivAt_quaternionMatrix_mul {I J K : Type*} [Fintype J]
    (A : ℝ → Matrix I J (Quaternion ℝ)) (B : ℝ → Matrix J K (Quaternion ℝ))
    (D : Matrix I J (Quaternion ℝ)) (E : Matrix J K (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun s => B s j k) (E j k) t) :
    ∀ i k, HasDerivAt (fun s => (A s * B s) i k)
      ((D * B t + A t * E) i k) t := by
  intro i k
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hB j k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using! h

def quaternionStarLinear : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' s q := by
    ext <;> simp

noncomputable def quaternionStarCLM : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  quaternionStarLinear.toContinuousLinearMap

theorem hasDerivAt_quaternionMatrix_star {I J : Type*}
    (A : ℝ → Matrix I J (Quaternion ℝ)) (D : Matrix I J (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    ∀ j i, HasDerivAt (fun s => (A s)ᴴ j i) (Dᴴ j i) t := by
  intro j i
  exact quaternionStarCLM.hasFDerivAt.comp_hasDerivAt t (hA i j)

theorem quaternionMatrix_conjTranspose_real_smul {I J : Type*}
    (s : ℝ) (A : Matrix I J (Quaternion ℝ)) : (s • A)ᴴ = s • Aᴴ := by
  apply Matrix.ext
  intro i j
  exact quaternionStarLinear.map_smul s (A j i)

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Form
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The faithful complex representation preserves the actual quaternionic quadratic form. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open scoped MatrixOrder ComplexOrder
open Matrix OAI.Analysis.PDE.Dirichlet

def quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) : Fin n → Quaternion ℝ :=
  fun i ↦ ⟨(v (i, 0)).re, (v (i, 0)).im, -(v (i, 1)).re, (v (i, 1)).im⟩

theorem hermitian_quadratic_im {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have e : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
  have h := congrArg Complex.im e
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_PositiveInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A positive quaternionic matrix has a genuine two-sided quaternionic inverse. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

def quaternionMulVecLinear {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (Fin n → Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' := by
    intro c z
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Positive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity of the signed Moore determinant on the entire positive cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem complex_posDef_segment_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix ι ι ℂ) + t • A).PosDef := by
  by_cases he : t = 1
  · simpa [he] using hA
  · exact (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 he))).add_posSemidef
      (hA.posSemidef.smul ht.1)

theorem continuousAt_complex_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := hA.det_pos.ne'
  simpa only [Ring.inverse_eq_inv'] using!
    (continuousAt_id.inv₀ hd : ContinuousAt (fun z : ℂ ↦ z⁻¹) A.det)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Monotone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict ellipticity and determinant monotonicity on the positive cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem complex_congruence_diag {ι : Type*} [Fintype ι]
    (A C : Matrix ι ι ℂ) (i : ι) :
    (C * A * Cᴴ) i i =
      star (fun j ↦ star (C i j)) ⬝ᵥ A *ᵥ (fun j ↦ star (C i j)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A positive definite matrix has strictly positive trace pairing with every
nonzero positive semidefinite matrix. -/
theorem complex_trace_mul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose] at hB0 ⊢
  have hC0 : C ≠ 0 := by
    intro h
    apply hB0
    simp [h]
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hC0 (Matrix.ext h)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hP := hA.posSemidef.mul_mul_conjTranspose_same C
  have heq : (C * A * Cᴴ).trace.re = ∑ k, ((C * A * Cᴴ) k k).re := by
    simp [Matrix.trace]
  rw [heq]
  apply Finset.sum_pos'
  · intro k _
    exact (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [complex_congruence_diag]
    apply (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos ?_)).1
    intro h
    have he := congrFun h j
    simp only [Pi.zero_apply, star_eq_zero] at he
    exact hij he

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Outer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affine dependence in arbitrary quaternionic directions. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix

def columnExtension {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  1 + vecMulVec (v - Pi.single k 1) (Pi.single k 1)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set FourierTransform Real
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The scaled kernel for the cycles-normalized Fourier multiplier `b(h·)`. -/
noncomputable def scaledInverseKernel (b : E → ℂ) (h : ℝ) (x : E) : ℂ :=
  ((h ^ Module.finrank ℝ E)⁻¹ : ℝ) • 𝓕⁻ b (h⁻¹ • x)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FourierMultiplier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def planeWave (ξ x : E) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem norm_planeWave (ξ x : E) : ‖planeWave ξ x‖ = 1 := by
  simp [planeWave, Complex.norm_exp]

def finiteWave {ι : Type*} [Fintype ι] (ξ : ι → E) (a : ι → ℂ) (x : E) : ℂ :=
  ∑ i, a i * planeWave (ξ i) x

end OAI.Analysis.PDE.Concentration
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

open OAI.LinearAlgebra.Moore

section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def directionalDerivative (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AffineField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order operator generated by an affine vector field. -/
def affineDerivative (f : E → ℝ) (e : E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  fderiv ℝ f x (e + A x)

end Calculus
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentTransform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet Matrix
open scoped Matrix ContDiff

local instance instNormedAddCommGroupMatrixFinQuaternionReal_solutions {n : ℕ} : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → Quaternion ℝ))
local instance instNormedSpaceRealMatrixFinQuaternion_solutions {n : ℕ} : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (Fin n → Fin n → Quaternion ℝ))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Genuine integration by parts for compactly supported test functions.
These lemmas use Haar integration, rather than postulating a Green identity. -/

noncomputable section

namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory Measure
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_directional {u : E → ℝ} (hu : ContDiff ℝ 1 u) (d : E) :
    Continuous (fun x ↦ fderiv ℝ u x d) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

end OAI.Analysis.PDE.Green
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

theorem directional_twice {v : E → ℝ} (hv : ContDiff ℝ 2 v) (a b x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ v y b) x a = fderiv ℝ (fderiv ℝ v) x a b := by
  have hD := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hD x) (differentiableAt_const b)]
  simp

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Energy_Comparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-segment energy comparison, with the cofactor estimate
derived from actual zero-boundary integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder

theorem continuous_integrableOn_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {S : Set E} (hb : Bornology.IsBounded S)
    {f : E → ℝ} (hf : Continuous f) : IntegrableOn f S := by
  have hk : IsCompact (closure S) := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hb.closure
  exact (hf.continuousOn.integrableOn_compact hk).mono_set subset_closure

end OAI.Analysis.PDE.Energy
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

theorem linear_form_exists_negative (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w, g w < 0 := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  by_cases hn : g w < 0
  · exact ⟨w, hn⟩
  · refine ⟨-w, ?_⟩
    simp only [map_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth defining-function cutoffs, including a uniformly bounded scaled
normal derivative. These are used for tangential-flux integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

def transitionSlope (t : ℝ) : ℝ := t * deriv Real.smoothTransition t

theorem transition_deriv_zero_left {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq, deriv_const]

theorem transition_deriv_zero_right {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]

theorem transitionSlope_zero_nonpos {t : ℝ} (ht : t ≤ 0) : transitionSlope t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [transitionSlope]
  · simp [transitionSlope, transition_deriv_zero_left ht]

theorem transitionSlope_zero_right {t : ℝ} (ht : 1 < t) : transitionSlope t = 0 := by
  simp [transitionSlope, transition_deriv_zero_right ht]

theorem continuous_transitionSlope : Continuous transitionSlope := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  exact continuous_id.mul hd

theorem exists_transitionSlope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖transitionSlope t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image continuous_transitionSlope).isBounded.exists_norm_le
  have h0 : 0 ≤ C := by
    have h := hC _ (mem_image_of_mem transitionSlope (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    simpa [transitionSlope] using h
  refine ⟨C,h0,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hC _ (mem_image_of_mem transitionSlope ht)
  · rcases not_and_or.mp ht with hleft | hright
    · rw [transitionSlope_zero_nonpos (le_of_lt (lt_of_not_ge hleft)), norm_zero]
      exact h0
    · rw [transitionSlope_zero_right (lt_of_not_ge hright), norm_zero]
      exact h0

def boundaryCutoff (r : ℝ) (k : ℕ) : ℝ := Real.smoothTransition (-((k : ℝ) + 1) * r)

theorem boundaryCutoff_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : boundaryCutoff r k = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hr

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_TangentialFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Tangential-flux integration by parts from smooth cutoffs and dominated
convergence, without postulating a surface divergence theorem. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory Measure
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r) (k : ℕ) :
    ContDiff ℝ 1 (fun x ↦ boundaryCutoff (r x) k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul hr)

theorem fderiv_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (k : ℕ) (x v : E) :
    fderiv ℝ (fun y ↦ boundaryCutoff (r y) k) x v =
      (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) *
        fderiv ℝ r x v := by
  have hi := ((hr.differentiable (by norm_num)) x).hasFDerivAt.const_mul (-((k : ℝ) + 1))
  have ho := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (-((k : ℝ) + 1) * r x)).hasDerivAt
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (ho.comp_hasFDerivAt x hi).fderiv
  simpa only [boundaryCutoff, Function.comp_def, _root_.smul_apply,
    smul_eq_mul, mul_assoc, mul_left_comm]
    using he

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_BoxGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Green identities on a periodic cell: opposite faces cancel before the
defining-function cutoff is removed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem integral_divergence_box_zero {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  have hc : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable (by norm_num) x).hasFDerivAt)
    hc.integrableOn_Icc]
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_congr_fun measurableSet_Icc (hface i), sub_self]

theorem product_divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    (∑ i, fderiv ℝ (fun y => φ y * F i y) x (d i)) =
      φ x * (∑ i, fderiv ℝ (F i) x (d i)) +
        ∑ i, fderiv ℝ φ x (d i) * F i x := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (φ * F i) x) (d i) = _
  rw [fderiv_mul (hφ.differentiable (by norm_num) x)
    ((hF i).differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem integral_product_divergence_box {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y) =
        φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      -(∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) := by
  have hz := integral_divergence_box_zero a b hab (fun i y => φ y * F i y)
    (fun i => hφ.mul (hF i)) hface
  simp_rw [product_divergence (fun i => Pi.single i 1) F hF hφ] at hz
  have hleft : Continuous (fun x => φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    hφ.continuous.mul (continuous_finsetSum _
      (fun i _ => continuous_directional (hF i) (Pi.single i 1)))
  have hright : Continuous (fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_directional hφ (Pi.single i 1)).mul (hF i).continuous)
  rw [integral_add hleft.integrableOn_Icc hright.integrableOn_Icc] at hz
  linarith

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_TimeTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual Hessians of test functions depending only on the extended time block. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

theorem second_fderiv_comp_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (L y))) x a b =
      fderiv ℝ (fderiv ℝ f) (L x) (L a) (L b) := by
  have hfL : ContDiff ℝ 2 (fun y => f (L y)) := hf.comp L.contDiff
  have hfirst : (fun y => fderiv ℝ (fun z => f (L z)) y b) =
      fun y => fderiv ℝ f (L y) (L b) := by
    funext y
    have h := congrArg (fun Q : E →L[ℝ] ℝ => Q b)
      (fderiv_comp y (hf.differentiable (by norm_num) (L y)) L.differentiableAt)
    simpa [Function.comp_def] using h
  have hg : ContDiff ℝ 1 (fun z => fderiv ℝ f z (L b)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  calc
    _ = fderiv ℝ (fun y => fderiv ℝ (fun z => f (L z)) y b) x a :=
      (directional_twice hfL a b x).symm
    _ = fderiv ℝ (fun y => fderiv ℝ f (L y) (L b)) x a := by rw [hfirst]
    _ = fderiv ℝ (fun z => fderiv ℝ f z (L b)) (L x) (L a) := by
      simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q a)
        (fderiv_comp x (hg.differentiable (by norm_num) (L x)) L.differentiableAt)
    _ = _ := directional_twice hf (L a) (L b) (L x)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_FiberCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Measure-preserving separation of the extended-time block from spatial fibers. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

def timeSpaceIndexEquiv (n s : ℕ) :
    (Fin 1 × Fin s) ⊕ (Fin n × Fin s) ≃ Fin (n + 1) × Fin s where
  toFun := Sum.elim (fun p => (0, p.2)) (fun p => (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl (0, p.2)) (fun i => Sum.inr (i, p.2)) p.1
  left_inv p := by
    rcases p with ⟨i, α⟩ | ⟨i, α⟩
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_NormalCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniform integral bound for the normal derivative of the boundary cutoff. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

def normalCutoffWeight (r : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r)

theorem normalCutoffWeight_nonneg (r : ℝ) (k : ℕ) : 0 ≤ normalCutoffWeight r k :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

theorem continuous_normalCutoffWeight (k : ℕ) : Continuous (fun r => normalCutoffWeight r k) :=
  continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
    (by norm_num)).comp (continuous_const.mul continuous_id))

theorem normalCutoffWeight_mul (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r = -transitionSlope (-((k : ℝ) + 1) * r) := by
  unfold normalCutoffWeight transitionSlope
  ring

theorem normalCutoffWeight_square_bound {C : ℝ}
    (hC : ∀ t, ‖transitionSlope t‖ ≤ C) (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r ^ 2 ≤ C * ‖r‖ := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ * ‖r‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalCutoffWeight_nonneg r k)]
      rw [mul_assoc, ← pow_two, sq_abs]
    _ = ‖transitionSlope (-((k : ℝ) + 1) * r)‖ * ‖r‖ := by
      rw [normalCutoffWeight_mul, norm_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg r)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_QuantitativeCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Explicit geometric constants for the normal-cutoff integral estimate. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory

def boxVolume {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∫ _x in Icc a b, (1 : ℝ)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_SmallFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Small lateral normal flux gives a small bulk Green error on a periodic cell. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

def CompatibleBoxFaces {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (r : (Fin (m + 1) → ℝ) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
    (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
    (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)

theorem cutoff_divergence_formula {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, boundaryCutoff (r x) k * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      ∫ x in Icc a b, normalCutoffWeight (r x) k *
        ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x := by
  have hg := integral_product_divergence_box a b hab F hF (contDiff_boundaryCutoff hr k) (by
    intro i y hy
    rcases hface i y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
      simp
    · rw [h1, h2]
      simp)
  have hflux (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
        -(normalCutoffWeight (r x) k * ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) := by
    simp_rw [fderiv_boundaryCutoff hr]
    unfold normalCutoffWeight
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hflux, integral_neg, neg_neg] using hg

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_InteriorCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative cutoff control using geometry only inside the sublevel. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem transition_deriv_zero_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · have hm : IsLocalMin Real.smoothTransition 0 := by
      filter_upwards [] with x
      simpa only [Real.smoothTransition.zero_of_nonpos le_rfl] using Real.smoothTransition.nonneg x
    exact hm.deriv_eq_zero
  · exact transition_deriv_zero_left ht

theorem normalCutoffWeight_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    normalCutoffWeight r k = 0 := by
  unfold normalCutoffWeight
  have ht : -((k : ℝ) + 1) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr
  rw [transition_deriv_zero_nonpos ht, mul_zero]

/-- No extension constants outside the domain enter this estimate. In particular,
a locally defined transverse field can be extended arbitrarily away from the
closed sublevel without weakening this bound. -/
theorem normalCutoffWeight_integral_bound_on_sublevel {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C D R : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hD0 : 0 ≤ D) (hR0 : 0 ≤ R)
    (hmin : ∀ x ∈ Icc a b, r x < 0 →
      c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (hD : ∀ x ∈ Icc a b, r x < 0 →
      ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ D)
    (hR : ∀ x ∈ Icc a b, r x < 0 → ‖r x‖ ≤ R)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      ((D + C * R) * boxVolume a b) / c := by
  let g := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hC0 : 0 ≤ C := (norm_nonneg (transitionSlope 0)).trans (hC 0)
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_directional hr (Pi.single i 1)).mul (hF i).continuous)
  have hd : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr.continuous
  have hwg : Continuous (fun x => normalCutoffWeight (r x) k * g x) := hw.mul hg
  have hright : Continuous (fun x => normalCutoffWeight (r x) k * g x + C * R) :=
    hwg.add continuous_const
  have hmain : (∫ x in Icc a b, c * normalCutoffWeight (r x) k) ≤
      ∫ x in Icc a b, normalCutoffWeight (r x) k * g x + C * R := by
    apply setIntegral_mono_on (continuous_const.mul hw).integrableOn_Icc hright.integrableOn_Icc
      measurableSet_Icc
    intro x hx
    change c * normalCutoffWeight (r x) k ≤ normalCutoffWeight (r x) k * g x + C * R
    by_cases hneg : r x < 0
    · have hh := mul_le_mul_of_nonneg_left (hmin x hx hneg) (normalCutoffWeight_nonneg (r x) k)
      have hs := (normalCutoffWeight_square_bound hC (r x) k).trans
        (mul_le_mul_of_nonneg_left (hR x hx hneg) hC0)
      change normalCutoffWeight (r x) k * c ≤ normalCutoffWeight (r x) k * (g x + r x ^ 2) at hh
      nlinarith
    · rw [normalCutoffWeight_zero (le_of_not_gt hneg), mul_zero, zero_mul, zero_add]
      exact mul_nonneg hC0 hR0
  have hchi : Continuous (fun x => boundaryCutoff (r x) k) := (contDiff_boundaryCutoff hr k).continuous
  have hchiD : Continuous (fun x => boundaryCutoff (r x) k * divF x) := hchi.mul hd
  have hdiv : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤ D * boxVolume a b := by
    change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤
      D * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    apply setIntegral_mono_on hchiD.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc
    intro x hx
    change boundaryCutoff (r x) k * divF x ≤ D * 1
    rw [mul_one]
    by_cases hneg : r x < 0
    · have hchi0 : 0 ≤ boundaryCutoff (r x) k := Real.smoothTransition.nonneg _
      have hchi1 : boundaryCutoff (r x) k ≤ 1 := Real.smoothTransition.le_one _
      have hnorm : ‖boundaryCutoff (r x) k * divF x‖ ≤ D := by
        rw [norm_mul, Real.norm_of_nonneg hchi0]
        calc
          _ ≤ boundaryCutoff (r x) k * D := mul_le_mul_of_nonneg_left (hD x hx hneg) hchi0
          _ ≤ 1 * D := mul_le_mul_of_nonneg_right hchi1 hD0
          _ = D := one_mul D
      exact (le_abs_self _).trans hnorm
    · rw [boundaryCutoff_zero (le_of_not_gt hneg), zero_mul]
      exact hD0
  have hconst : (∫ x in Icc a b, C * R) = C * R * boxVolume a b := by
    change _ = C * R * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    simp only [mul_one]
  rw [integral_const_mul, integral_add hwg.integrableOn_Icc continuous_const.integrableOn_Icc,
    hconst] at hmain
  have hformula := cutoff_divergence_formula a b hab F hF hr hface k
  change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
    ∫ x in Icc a b, normalCutoffWeight (r x) k * g x at hformula
  rw [← hformula] at hmain
  apply (le_div_iff₀ hc).mpr
  nlinarith

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_LocalExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth localization near a compact sublevel, without altering the domain. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter
open scoped Topology Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_smooth_cutoff_near_compact {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {k : ℕ∞} :
    ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0)) := by
  have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun x hx hk => hx (hKU hk))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hK.isClosed hd (n := k)
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    exact hf0.filter_mono (nhds_le_nhdsSet hx)

omit [FiniteDimensional ℝ E] in
theorem contDiff_cutoff_smul {U : Set E} (hU : IsOpen U) {k : ℕ∞}
    {χ : E → ℝ} (hχ : ContDiff ℝ k χ)
    (hzero : ∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0))
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [hy, zero_smul]

/-- Extending a defining function by a positive constant introduces no new
sublevel points and preserves every derivative near the original sublevel. -/
theorem exists_global_sublevel_extension {U : Set E} (hU : IsOpen U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hK : IsCompact {x | r x ≤ δ})
    (hKU : {x | r x ≤ δ} ⊆ U) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x, R x < 0 ↔ r x < 0) ∧ (∀ x, R x ≤ 0 ↔ r x ≤ 0) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ := exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R := by
    exact (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hx.trans hδ)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_⟩
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hx).le)
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hx))) hx

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real spatial coordinates: one ignored periodic real coordinate and two
imaginary fiber coordinates per complex fiber dimension. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

def complexSpatialProjection (c : (ι × Fin 3) ≃ Fin N) :
    (Fin N → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 1))) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 2)))

def realSpatialLift (c : (ι × Fin 3) ≃ Fin N) :
    (ι → ℂ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if (c.symm j).2 = 1 then Complex.reCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else if (c.symm j).2 = 2 then Complex.imCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else 0

omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_apply (c : (ι × Fin 3) ≃ Fin N) (x : Fin N → ℝ) (i : ι) :
    complexSpatialProjection c x i = (x (c (i, 1)) : ℂ) + Complex.I * x (c (i, 2)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_realSpatialLift (c : (ι × Fin 3) ≃ Fin N) (v : ι → ℂ) :
    complexSpatialProjection c (realSpatialLift c v) = v := by
  ext i
  simp [complexSpatialProjection, realSpatialLift, Complex.ext_iff]

omit [DecidableEq ι] in
theorem complexSpatialProjection_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖complexSpatialProjection c‖ ≤ 2 := by
  apply (complexSpatialProjection c).opNorm_le_bound (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [complexSpatialProjection_apply]
  calc
    _ ≤ ‖(x (c (i, 1)) : ℂ)‖ + ‖Complex.I * x (c (i, 2))‖ := norm_add_le _ _
    _ = ‖x (c (i, 1))‖ + ‖x (c (i, 2))‖ := by simp
    _ ≤ 2 * ‖x‖ := by linarith [norm_le_pi_norm x (c (i, 1)), norm_le_pi_norm x (c (i, 2))]

omit [DecidableEq ι] in
theorem realSpatialLift_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖realSpatialLift c‖ ≤ 1 := by
  apply (realSpatialLift c).opNorm_le_bound (by norm_num)
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  simp only [realSpatialLift, ContinuousLinearMap.pi_apply]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm v _)
  · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v _)
  · simp

theorem sum_coordinate_derivative (L : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    (∑ i, L (Pi.single i 1) * v i) = L v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i, L (v i • Pi.single i (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = L (∑ i, v i • Pi.single i (1 : ℝ)) := (map_sum L _ _).symm
    _ = L v := congrArg L hv

def liftedSpatialField (c : (ι × Fin 3) ≃ Fin N) (V : (ι → ℂ) → (ι → ℂ)) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  fun x => realSpatialLift c (V (complexSpatialProjection c x))

omit [DecidableEq ι] in
theorem contDiff_liftedSpatialField (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} {k : WithTop ℕ∞} (hV : ContDiff ℝ k V) :
    ContDiff ℝ k (liftedSpatialField c V) :=
  (realSpatialLift c).contDiff.comp (hV.comp (complexSpatialProjection c).contDiff)

omit [DecidableEq ι] in
theorem liftedSpatialField_fderiv (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x)) :
    fderiv ℝ (liftedSpatialField c V) x = (realSpatialLift c).comp
      ((fderiv ℝ V (complexSpatialProjection c x)).comp (complexSpatialProjection c)) :=
  ((realSpatialLift c).hasFDerivAt.comp x
    (hV.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt)).fderiv

omit [DecidableEq ι] in
theorem liftedSpatialField_derivative_norm_le (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x))
    {C : ℝ} (hC : ‖fderiv ℝ V (complexSpatialProjection c x)‖ ≤ C) :
    ‖fderiv ℝ (liftedSpatialField c V) x‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [liftedSpatialField_fderiv c x hV]
  calc
    _ ≤ ‖realSpatialLift c‖ *
        (‖fderiv ℝ V (complexSpatialProjection c x)‖ * ‖complexSpatialProjection c‖) :=
      ((realSpatialLift c).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (C * 2) := by
      gcongr
      · exact realSpatialLift_norm_le c
      · exact complexSpatialProjection_norm_le c
    _ = 2 * C := by ring

omit [DecidableEq ι] in
theorem liftedSpatialField_transverse (c : (ι × Fin 3) ≃ Fin N)
    {R : (ι → ℂ) → ℝ} (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ)
    (hR : DifferentiableAt ℝ R (complexSpatialProjection c x)) :
    (∑ i, fderiv ℝ (R ∘ complexSpatialProjection c) x (Pi.single i 1) *
      liftedSpatialField c V x i) =
      fderiv ℝ R (complexSpatialProjection c x) (V (complexSpatialProjection c x)) := by
  rw [sum_coordinate_derivative,
    (hR.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, liftedSpatialField,
    complexSpatialProjection_realSpatialLift]

theorem vectorField_divergence_norm_le {W : (Fin N → ℝ) → (Fin N → ℝ)}
    {x : Fin N → ℝ} (hW : DifferentiableAt ℝ W x)
    {C : ℝ} (hC : ‖fderiv ℝ W x‖ ≤ C) :
    ‖∑ i, fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ ≤ (N : ℝ) * C := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ :=
      norm_sum_le Finset.univ (fun i : Fin N =>
        (fderiv ℝ (fun y => W y i) x) (Pi.single i (1 : ℝ)))
    _ ≤ ∑ _i : Fin N, C := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hW.hasFDerivAt
      change ‖fderiv ℝ ((ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ) ∘ W) x
        (Pi.single i 1)‖ ≤ C
      rw [hi.fderiv]
      change ‖(fderiv ℝ W x (Pi.single i 1)) i‖ ≤ C
      have hsingle : ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
        intro j
        by_cases hj : i = j <;> simp [hj]
      calc
        _ ≤ ‖fderiv ℝ W x (Pi.single i 1)‖ := norm_le_pi_norm _ _
        _ ≤ ‖fderiv ℝ W x‖ * ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ :=
          (fderiv ℝ W x).le_opNorm _
        _ ≤ ‖fderiv ℝ W x‖ * 1 := by
          exact mul_le_mul_of_nonneg_left hsingle (norm_nonneg _)
        _ ≤ C := by simpa only [mul_one] using hC
    _ = (N : ℝ) * C := by simp

omit [DecidableEq ι] in
theorem abs_coordinate_le_complexProjection_norm (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (hj : (c.symm j).2 ≠ 0) :
    ‖x j‖ ≤ ‖complexSpatialProjection c x‖ := by
  rcases c.surjective j with ⟨⟨i, k⟩, rfl⟩
  simp only [Equiv.symm_apply_apply] at hj
  fin_cases k
  · exact False.elim (hj rfl)
  · have h := Complex.abs_re_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)
  · have h := Complex.abs_im_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)

omit [Fintype ι] [DecidableEq ι] in
theorem liftedSpatialField_zero_real (c : (ι × Fin 3) ≃ Fin N)
    (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ) (j : Fin N)
    (hj : (c.symm j).2 = 0) : liftedSpatialField c V x j = 0 := by
  simp [liftedSpatialField, realSpatialLift, hj]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A scale-independent cutoff integral bound for the actual physical fibers,
including the periodic real spatial variables. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def physicalBoxLower (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 0 else -29

def physicalBoxUpper (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 1 else 29

omit [Fintype ι] [DecidableEq ι] in
theorem physicalBoxLower_le_upper (c : (ι × Fin 3) ≃ Fin (m + 1)) :
    physicalBoxLower c ≤ physicalBoxUpper c := by
  intro j
  simp only [physicalBoxLower, physicalBoxUpper]
  split_ifs <;> norm_num

omit [DecidableEq ι] in
theorem physicalBox_compatible_faces (c : (ι × Fin 3) ≃ Fin (m + 1))
    (R : (ι → ℂ) → ℝ) (V : (ι → ℂ) → (ι → ℂ))
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28) :
    CompatibleBoxFaces (physicalBoxLower c) (physicalBoxUpper c)
      (R ∘ complexSpatialProjection c) (fun i x => liftedSpatialField c V x i) := by
  intro i y hy
  by_cases hi : (c.symm i).2 = 0
  · exact Or.inr (Or.inr ⟨liftedSpatialField_zero_real c V _ i hi,
      liftedSpatialField_zero_real c V _ i hi⟩)
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxUpper c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxUpper, ite_eq_right hi, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, ite_eq_right hi] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxLower c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxLower, ite_eq_right hi, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, ite_eq_right hi] at hb
      linarith

omit [DecidableEq ι] in
theorem physical_extension_cutoff_bound (c : (ι × Fin 3) ≃ Fin (m + 1))
    {R : (ι → ℂ) → ℝ} {V : (ι → ℂ) → (ι → ℂ)}
    (hR : ContDiff ℝ 3 R) (hV : ContDiff ℝ 3 V)
    {C S : ℝ} (hC : 0 ≤ C) (hS : ∀ t, ‖transitionSlope t‖ ≤ S)
    (hgeom : ∀ q, R q ≤ 0 →
      1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
      ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28)
    (k : ℕ) :
    (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
      normalCutoffWeight (R (complexSpatialProjection c x)) k) ≤
      ((m + 1 : ℝ) * (2 * C) + S) *
        boxVolume (physicalBoxLower c) (physicalBoxUpper c) := by
  have hW := contDiff_liftedSpatialField c hV
  have hR' : ContDiff ℝ 1 (R ∘ complexSpatialProjection c) :=
    (hR.of_le (by norm_num)).comp (complexSpatialProjection c).contDiff
  have hF : ∀ i, ContDiff ℝ 1 (fun x => liftedSpatialField c V x i) := fun i =>
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp
      (hW.of_le (by norm_num))
  have hbound := normalCutoffWeight_integral_bound_on_sublevel
    (physicalBoxLower c) (physicalBoxUpper c) (physicalBoxLower_le_upper c)
    (fun i x => liftedSpatialField c V x i) hF hR'
    (c := 1) (C := S) (D := (m + 1 : ℝ) * (2 * C)) (R := 1)
    (by norm_num) hS (by positivity) (by norm_num) ?_ ?_ ?_
    (physicalBox_compatible_faces c R V (fun q hq => (hgeom q hq).2.2.2)) k
  · simpa only [mul_one, div_one, Function.comp_apply] using hbound
  · intro x hx hneg
    rw [liftedSpatialField_transverse c V x (hR.differentiable (by norm_num) _)]
    exact (hgeom _ (le_of_lt hneg)).1
  · intro x hx hneg
    have hd := vectorField_divergence_norm_le (hW.differentiable (by norm_num) x)
      (liftedSpatialField_derivative_norm_le c x (hV.differentiable (by norm_num) _)
        (hgeom _ (le_of_lt hneg)).2.1)
    simpa only [Nat.cast_add, Nat.cast_one] using hd
  · intro x hx hneg
    exact (hgeom _ (le_of_lt hneg)).2.2.1

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_CellGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual physical fiber as a regular sublevel in a rectangular periodic
cell. The rational defining function is replaced only outside its closed
sublevel; no boundary chart or defining-function regularity is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

def physicalOptionCoordinates {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    (Option (Fin d) × Fin 3) ≃ Fin (m + 1) :=
  (Equiv.prodCongr (finSuccEquiv d).symm (Equiv.refl (Fin 3))).trans c

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeCurrent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

local instance instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_1 {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance instNormedSpaceRealMatrixQuaternion_solutions_1 {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_GaussianJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory FourierTransform Real
open scoped FourierTransform ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def standardGaussian (x : E) : ℂ := Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_InverseGaussian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def inverseStandardGaussian (x : F) : ℂ := Complex.exp ((Real.pi : ℂ) * ‖x‖ ^ 2)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_GaussianPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology

abbrev TransverseSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ComplexConjugate

local instance instMeasureSpaceUnitAddCircle_solutions_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_1_r7c4be1_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_1_r7c4be1_2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) : C(UnitAddTorus D, ℂ) :=
  ∑ i, a i • UnitAddTorus.mFourier (m i)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FiniteFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ComplexConjugate

local instance finiteFourierCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Current
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

noncomputable def currentTimeFactor {d : ℕ} (W v : Fin d → ℂ) : ℂ :=
  (1 + (∑ i, W i * v i) / 2) / (Real.sqrt 2 : ℂ)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_GaussianKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory
open scoped ContDiff

def gaussianDerivativeOrder (d : ℕ) : ℕ := 2 * (d + 3)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Multiplier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

def currentScalarPart {d : ℕ} (j : Fin 2) (W v : Fin d → ℂ) : ℝ :=
  if j = 0 then (currentTimeFactor W v).re else (currentTimeFactor W v).im

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_RegularizedDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

local instance instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_2 {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance instNormedSpaceRealMatrixQuaternion_solutions_2 {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
local instance instContinuousENormMatrixQuaternionRealOfFintype_solutions {ι : Type*} [Fintype ι] : ContinuousENorm (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Quaternion ℝ))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Maximum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A maximum on a compact representative set is a genuine local maximum at
every interior maximizing point. No artificial cell-face boundary condition
is needed. The representative map need not be continuous. -/
theorem localMax_of_compact_representatives {r f : E → ℝ} {K : Set E} (p : E → E)
    (hr : Continuous r) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    {y : E} (hy : r y < 0) (hmax : IsMaxOn f K y) : IsLocalMax f y := by
  have hnear : ∀ᶠ z in 𝓝 y, r z < 0 := (isOpen_lt hr continuous_const).mem_nhds hy
  filter_upwards [hnear] with z hz
  rw [← hfp z hz.le]
  exact hmax (hrep z hz.le)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Representatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Reduce the periodic coordinates modulo any full lattice, leaving the
transverse coordinates unchanged. -/
def latticeRepresentative (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)

/-- A compact fundamental cell cut out by the physical domain. -/
def latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}

theorem isCompact_latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r) :
    IsCompact (latticeSublevelCell e b C r) := by
  apply IsCompact.inter_right _ (isClosed_le hr continuous_const)
  exact (b.parallelepiped.isCompact.prod hC).image e.symm.continuous

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_TorusPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory

local instance torusPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Translation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem second_fderiv_translation (f : E → F) (a x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x = fderiv ℝ (fderiv ℝ f) (a + x) := by
  have hD : fderiv ℝ (fun y ↦ f (a + y)) = fun y ↦ fderiv ℝ f (a + y) :=
    funext fun y ↦ fderiv_comp_add_left a
  rw [hD, fderiv_comp_add_left]

end Normed

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Calculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

theorem lattice_translate_eq (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TraceCoercivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The non-divergence-form real elliptic operator, acting on the actual
gradient derivative. -/
def ellipticTrace (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LocalExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localization of the boundary estimate. No extension of a solution or its
equation through the artificial outer edge of a chart is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_contDiff_extension_near_compact {K : Set E} (hK : IsCompact K)
    {f : E → F} {k : ℕ} (hf : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g : E → F, ContDiff ℝ k g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U : Set E := {x | ContDiffAt ℝ k f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ k f x from hx).eventually (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hK hU hf (k := (k : ℕ∞))
  refine ⟨fun x => χ x • f x, OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hχzero
    (fun x hx => (show ContDiffAt ℝ k f x from hx).contDiffWithinAt), ?_⟩
  intro x hx
  filter_upwards [hχone x hx] with y hy
  simp only [hy, one_smul]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ComparisonLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.LinearAlgebra.Moore

theorem exists_contDiff_extension_near_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Piola
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory

def coordinateDivergence {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ F x (Pi.single i 1)) i

/-- The constant-linear Piola pullback, with its common Jacobian factor
omitted. The factor cancels from every zero-divergence Green identity. -/
def linearPiola {m : ℕ} (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) : (Fin m → ℝ) → (Fin m → ℝ) :=
  L.symm ∘ F ∘ L

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_LocalizedCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform weighted cutoff control for a time-local extension of the actual
rational fiber defining function. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology

theorem normalCutoffWeight_eq_of_sublevel {r R : ℝ}
    (heq : r < 0 → R = r) (hneg : R < 0 ↔ r < 0) (k : ℕ) :
    normalCutoffWeight R k = normalCutoffWeight r k := by
  by_cases h : r < 0
  · rw [heq h]
  · rw [normalCutoffWeight_zero (le_of_not_gt h),
      normalCutoffWeight_zero (le_of_not_gt (fun hR => h (hneg.mp hR)))]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LargeBackground
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- The manuscript's large background parameter in physical dimension `d+1`. -/
def largeBackground (d : ℕ) (h : ℝ) : ℝ := (h ^ (30 * (d + 1)))⁻¹

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_PatchVolume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Green

/-- A rectangular subpatch of the manuscript's output patch. Its transverse
radius is at most `γ`, and its volume has the required `γ^(2d)` scale. -/
def outputParameterPatch (d : ℕ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  Set.pi univ (fun i => Metric.closedBall 0 (i.elim (1 / 400) (fun _ => γ / (d + 1))))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_MeanKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def meanPotential (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

noncomputable def meanWeight (x : E) : ℝ := 2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_WeightedAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

noncomputable def weightedBallAverage (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ y, meanWeight y * f (x + r • y)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_RadialBarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set

/-- A logarithmic barrier whose positive radial Laplacian absorbs the
zeroth-order term produced by averaging over a fixed real-time interval. -/
noncomputable def cylinderRadialBarrier (r : ℝ) : ℝ :=
  (1 + r ^ 2 / 100) * (Real.log 3 - Real.log r) + (r ^ 2 - 9) / 100

noncomputable def cylinderRadialBarrierDeriv (r : ℝ) : ℝ :=
  r / 50 * (Real.log 3 - Real.log r) + r / 100 - 1 / r

@[simp] theorem cylinderRadialBarrier_three : cylinderRadialBarrier 3 = 0 := by
  norm_num [cylinderRadialBarrier]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_RadialComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology ContDiff

noncomputable def radialHelmholtz (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / 100

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EscapeBarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set
open scoped ContDiff

/-- The inner-to-outer logarithmic barrier, with a quadratic correction
that absorbs the finite-time Dirichlet eigenvalue. -/
noncomputable def cylinderEscapeBarrier (ρ r : ℝ) : ℝ :=
  Real.log r - Real.log ρ + (-Real.log ρ) * (r ^ 2 - ρ ^ 2)

noncomputable def cylinderEscapeBarrierDeriv (ρ r : ℝ) : ℝ :=
  1 / r + 2 * (-Real.log ρ) * r

@[simp] theorem cylinderEscapeBarrier_inner (ρ : ℝ) : cylinderEscapeBarrier ρ ρ = 0 := by
  simp [cylinderEscapeBarrier]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_TimeWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ContDiff

noncomputable def cylinderTimeWeight (t : ℝ) : ℝ := Real.cos (t / 10)
noncomputable def cylinderTimeWeightDeriv (t : ℝ) : ℝ := -Real.sin (t / 10) / 10
noncomputable def cylinderTimeEnd : ℝ := 5 * Real.pi

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CorrectedEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory InnerProductSpace Laplacian Set
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) : ℝ :=
  16 - (z i) ^ 2 - (z j) ^ 2

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalLatticeExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

def splitLatticeShift (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun z := e.symm (z, 0)
  map_zero' := by simp
  map_add' z w := by
    simp only [Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Solution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

def packetFullCoordinates (n : ℕ) : (Fin (n + 3) × Fin 3) ≃ Fin ((3 * n + 8) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

def packetSpatialCoordinates (n : ℕ) : (Fin (n + 2) × Fin 3) ≃ Fin ((3 * n + 5) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Error
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise

def packetFluxConstant (d : ℕ) : ℝ := 40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LogarithmicScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology

def packetLogScale (D h : ℝ) : ℝ := D * (1 + Real.log h⁻¹)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.PDE.Concentration
open scoped Topology

def logarithmicSectorWidth (γ₀ L : ℝ) : ℝ := γ₀ / Real.sqrt L

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_TorusCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Fourier.WavePackets

local instance torusCoordinatesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_PeriodicMixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

local instance periodicMixedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FiniteSector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

local instance finiteSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ProjectedSector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

local instance projectedSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_PeriodicNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Fourier.WavePackets
open scoped ENNReal

local instance periodicNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Bernstein
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal

local instance bernsteinCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance bernsteinCircleHaar_r7c4be1_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance bernsteinCircleProbability_r7c4be1_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def frequencyBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AmplitudeCount
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

local instance amplitudeCountCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Preprojection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal FourierTransform ContDiff

local instance preprojectionCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Amplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff

noncomputable def amplitudeTruncation {X : Type*} (a : ℝ) (f : X → ℂ) : X → ℂ :=
  {x | ‖f x‖ < a}.indicator f

noncomputable def amplitudePiece {X : Type*} (j : ℕ) (f : X → ℂ) : X → ℂ :=
  {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)}.indicator f

section Periodic

noncomputable local instance amplitudeCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end Periodic

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform

noncomputable local instance assemblyCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_RestrictedSector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff

noncomputable local instance restrictedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SectorNormBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
open scoped ENNReal

local instance sectorNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorFromPDE
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal

local instance sectorFromPDECircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_NormalizedCritical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal ContDiff

local instance normalizedCriticalCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AllScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

local instance allScalesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FixedData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

local instance instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance instNormedSpaceRealMatrixQuaternion_solutions {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_ParameterExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Move the parameter into the nonperiodic factor without changing any
spatial period. -/
def parameterLatticeSplit (e : E ≃L[ℝ] P × V) : (Z × E) ≃L[ℝ] P × (Z × V) where
  toFun p := ((e p.2).1, p.1, (e p.2).2)
  invFun p := (p.2.1, e.symm (p.1,p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [Prod.mk_add_mk]
  map_smul' c p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_Coefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

local instance instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_1 {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance instNormedSpaceRealMatrixQuaternion_solutions_1 {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {X F}

def boundedEvaluation (x : X) : (X →ᵇ F) →L[ℝ] F :=
  BoundedContinuousFunction.evalCLM ℝ x

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NormalRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def realTangentProjection (ν v : E) : E := v - ⟪ν, v⟫_ℝ • ν

end Inner
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_ChartJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The first and second stored jets are genuinely Hölder on a closed
half-chart.  The first-jet bound is derived from the second jet by the
mean-value theorem up to the boundary, not assumed as additional data. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance chartJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance chartJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance chartJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance chartJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderDirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance dirichletFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance dirichletFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance dirichletSecondDerivativeNormedGroup_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance dirichletSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_ScalarExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X}

/-- The scalar McShane formula for the snowflake distance. -/
def holderInfExtension (f : K → ℝ) (H α : ℝ) (x : X) : ℝ :=
  ⨅ y : K, f y + H * dist x y ^ α

/-- Bounded scalar extension, preserving both the supremum bound and the
Hölder constant on a nonempty subset. -/
def boundedHolderExtension (f : K → ℝ) (B H α : ℝ) (x : X) : ℝ :=
  min B (holderInfExtension f H α x)

end OAI.Analysis.Normed.Function.Holder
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

def radialCutoff (r : ℝ) (y : E) : ℝ :=
  Real.smoothTransition ((4 - ‖r⁻¹ • y‖ ^ 2) / 3)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform first-jet Hölder control on a physical chart. Only the stored
second-order norm is used; no global differentiable representative is assumed. -/

noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance gradientLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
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

/-- The symmetric trace representative of a real linear functional on
endomorphisms. It is constructed explicitly, without a spectral assumption. -/
def symmetricTraceDual {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order commutator for a variable tangent vector field. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fieldDerivative (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)

end Calculus

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderExt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance extFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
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

local instance localizationFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance localizationFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

local instance localizationSecondGroup_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondSpace_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- The values and two genuine derivatives, with a common Hölder bound
on a specified set. This predicate imposes nothing off that set. -/
structure C2JetHolderBoundsOn (u : E → ℝ) (S : Set E) (α N : ℝ) : Prop where
  value : ∀ x ∈ S, ‖u x‖ ≤ N
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N
  value_sub : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ N*‖x-y‖^α
  first_sub : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ N*‖x-y‖^α
  second_sub : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ N*‖x-y‖^α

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

local instance chartJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The numerical chart constant depends only on chart and set bounds. -/
def chartJetConstant (L D α : ℝ) : ℝ :=
  1+L+(L^2+L)+(L^2*L^α+(3*L^2+L)*D)+L*D+(L^2+L)*D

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

local instance lowerHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance lowerHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance lowerHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder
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

open OAI.Analysis.PDE.Schauder

def indexedNondivergenceOperator {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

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

local instance isometryFirstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedGroup_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedSpace_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffForcing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A concrete Hölder-space representative of the localized forcing. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

def matrixEntryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))

@[simp] theorem matrixEntryCLM_apply {m : ℕ} (i j : Fin m) (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixEntryCLM i j A = A i j := rfl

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

def matrixCongruenceCLM {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => P * A * P.transpose
    map_add' := by intro A B; simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro c A; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

@[simp] theorem matrixCongruenceCLM_apply {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) :
    matrixCongruenceCLM P A = P * A * P.transpose := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
local notation "E" => EuclideanSpace ℝ I
local instance gradientBoundaryFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderPeriodicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

namespace C2Holder

local instance periodicFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance periodicFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance periodicSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Periodicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodicity of the genuine stored first derivative, including the
boundary where differentiability of the zero extension is not assumed. -/

noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance gradientPeriodFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A bounded gradient lift obtained from local stored-jet bounds. The
periodic globalization shifts both points by the same lattice vector. -/

noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Interior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance gradientInteriorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Periodic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A bounded gradient lift obtained from local stored-jet bounds. The
periodic globalization shifts both points by the same lattice vector. -/

noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientPeriodicFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance


end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Joint differentiation of bounded continuous function families whose
spatial derivatives are controlled in the same bounded-function topology. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def zeroEvalCLM (K : Set E) (x : E) : (K →ᵇ F) →L[ℝ] F := by
  classical
  exact if hx : x ∈ K then BoundedContinuousFunction.evalCLM ℝ ⟨x,hx⟩ else 0

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Joint C² evaluation for a normed linear space with two genuine bounded spatial jets. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

local instance firstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance firstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_DerivativeTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedTraceFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedTraceFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointWithinLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

local instance withinFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance withinFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance withinSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance withinSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_C2Regularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedC2FirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedC2FirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedC2SecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual joint C² regularity up to the boundary of a regular physical domain. -/
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance closedJointFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine global C² function representing a parameterized stored-jet
family near one parameter value, on the entire closed physical domain. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance extensionFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderStrongLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α β M : ℝ}

local instance strongFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance strongFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance strongSecondNormedGroup_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance strongSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_DirichletFourthSourceHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative Hölder calculus for finite-jet expressions. Constants are chosen
before the input fields. In particular, differentiating a smooth expression in
lower jets only asks for Hölder bounds on the next jets, not their derivatives. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

local instance sourceHolderOperatorGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance sourceHolderOperatorSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_SmoothPeriodicExtensionJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A classical representative of a closed C²,α value has precisely the
stored first and second derivatives, including at the boundary. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance extensionJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extensionJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extensionJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Green

def halfspaceGapCutoff (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*t-1)

def halfspaceGapSlope (n : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)+1)*deriv Real.smoothTransition (((n:ℝ)+1)*t-1)

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CellL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

abbrev CellCoordinates (m : ℕ) := Fin (m + 1) → ℝ
abbrev CellVectors (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

def cellGradient (u : CellCoordinates m → ℝ) (x : CellCoordinates m) : CellVectors m :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ u x (Pi.single i 1))

@[simp] theorem cellGradient_apply (u : CellCoordinates m → ℝ) (x : CellCoordinates m)
    (i : Fin (m + 1)) : cellGradient u x i = fderiv ℝ u x (Pi.single i 1) := rfl

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_CalculusWeakDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Genuine difference quotients for the weak-to-classical elliptic regularity argument. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak

def differenceQuotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (h : ℝ) (u : E → F) (x : E) : F :=
  h⁻¹ • (u (x + h • v) - u x)

theorem differenceQuotient_eq_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : E → F) (hu : ContDiff ℝ 1 u) (v x : E) {h : ℝ} (hh : h ≠ 0) :
    differenceQuotient v h u x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ u (x + t • (h • v)) v := by
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • (h • v)) (h • v) t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (h • v)).const_add x
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => u (x + t • (h • v)))
      (h • fderiv ℝ u (x + t • (h • v)) v) t := by
    simpa only [map_smul, Function.comp_def] using!
      (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hc : Continuous (fun t : ℝ => fderiv ℝ u (x + t • (h • v)) v) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((continuous_const.smul hc).intervalIntegrable 0 1)
  simp only [zero_smul, add_zero, one_smul, intervalIntegral.integral_smul] at hi
  unfold differenceQuotient
  rw [← hi, smul_smul, inv_mul_cancel₀ hh, one_smul]

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_L2Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

theorem coefficient_memLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    MemLp (fun x ↦ A x (f x)) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · have hc : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [hAM] with x hx
    exact ((A x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication by a measurable, essentially bounded coefficient field
on the actual L² space of vector fields. -/
def coefficientLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) : Lp E 2 μ :=
  (coefficient_memLp A hA hAM f).toLp (fun x ↦ A x (f x))

theorem coefficientLp_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLp A hA hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  (coefficient_memLp A hA hAM f).coeFn_toLp

theorem norm_coefficientLp_le (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (_ : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    ‖coefficientLp A hA hAM f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientLp_ae A hA hAM f, hAM] with x hx hAx
  rw [hx]
  exact ((A x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))

def coefficientLpLinear (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun := coefficientLp A hA hAM
  map_add' f g := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (f + g), coefficientLp_ae A hA hAM f,
      coefficientLp_ae A hA hAM g, Lp.coeFn_add f g,
      Lp.coeFn_add (coefficientLp A hA hAM f) (coefficientLp A hA hAM g)] with x hsum hf hg hadd hout
    simp only [hsum, hout, hf, hg, hadd, Pi.add_apply, map_add]
  map_smul' c f := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (c • f), coefficientLp_ae A hA hAM f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (coefficientLp A hA hAM f)] with x hsmul hf hin hout
    simp only [hsmul, hout, hf, hin, Pi.smul_apply, map_smul, RingHom.id_apply]

def coefficientLpCLM (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (coefficientLpLinear A hA hAM).mkContinuous M (norm_coefficientLp_le A hA hM hAM)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_HalfspaceTestGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

def halfspaceTest (n : ℕ) (k : Fin d) (φ : (Fin d→ℝ)→ℝ) (x : Fin d→ℝ) : ℝ :=
  halfspaceGapCutoff n (x k)*φ x

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Matrix
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

def normalScale (k : Fin d) (a : ℝ) : (Fin d→ℝ)→L[ℝ] (Fin d→ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ (if i=k then a else 1) • ContinuousLinearMap.proj i)

@[simp] theorem normalScale_apply (k : Fin d) (a : ℝ) (x : Fin d→ℝ) (i : Fin d) :
    normalScale k a x i=(if i=k then a else 1)*x i := rfl

@[simp] theorem normalScale_apply_same (k : Fin d) (a : ℝ) (x : Fin d→ℝ) :
    normalScale k a x k=a*x k := by simp

@[simp] theorem normalScale_one (k : Fin d) (x : Fin d→ℝ) : normalScale k 1 x=x := by
  ext i
  simp

theorem normalScale_comp (k : Fin d) (a b : ℝ) (x : Fin d→ℝ) :
    normalScale k a (normalScale k b x)=normalScale k (a*b) x := by
  ext i
  by_cases hi : i=k <;> simp [hi,mul_assoc]

def normalScaleEquiv (k : Fin d) (a : ℝ) (ha : a≠0) : (Fin d→ℝ)≃L[ℝ] (Fin d→ℝ) where
  toLinearEquiv :=
    { toFun := normalScale k a
      invFun := normalScale k a⁻¹
      map_add' := (normalScale k a).map_add
      map_smul' := (normalScale k a).map_smul
      left_inv := fun x ↦ by rw [normalScale_comp,inv_mul_cancel₀ ha,normalScale_one]
      right_inv := fun x ↦ by rw [normalScale_comp,mul_inv_cancel₀ ha,normalScale_one] }
  continuous_toFun := (normalScale k a).continuous
  continuous_invFun := (normalScale k a⁻¹).continuous

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Extension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

def reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  {y | 0 < y k}.indicator u x +
    ∑ j, {y | y k < 0}.indicator (fun y ↦ c j * u (normalScale k (a j) y)) x

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Support
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

def reflectedSupport (k : Fin d) (a : Fin N → ℝ) (K : Set (Fin d → ℝ)) :
    Set (Fin d → ℝ) := K ∪ ⋃j, normalScale k (a j)⁻¹ '' K

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

def reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  φ x + ∑j, c j * φ (normalScale k (a j)⁻¹ x)

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Operator_ClosedSubspace_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness can be checked after the isometric inclusion of a complete linear
subspace.  Closedness enters through limits of difference quotients, not through
any assumed differentiability of a choice of inverse. -/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace OAI.Analysis.Normed.Operator.ClosedSubspace

universe u

variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def postcompIsometry (e : F →ₗᵢ[ℝ] G) :
    (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) where
  toLinearMap := (ContinuousLinearMap.compL ℝ E F G e.toContinuousLinearMap).toLinearMap
  norm_map' L := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
      intro x
      simpa using L.le_opNorm x
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa using (e.toContinuousLinearMap.comp L).le_opNorm x

@[simp] theorem postcompIsometry_apply (e : F →ₗᵢ[ℝ] G) (L : E →L[ℝ] F) :
    postcompIsometry e L = e.toContinuousLinearMap.comp L := rfl

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_DensityPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The positive affine density path used in the Dirichlet continuity method. -/
def densityPath (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x

theorem contDiff_densityPath {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) (t : ℝ) :
    ContDiff ℝ 2 (densityPath F₀ F₁ t) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_WeakGradient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) : CellVectors m := φ x • EuclideanSpace.single j 1

@[simp] theorem inner_coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) (v : CellVectors m) :
    inner ℝ (coordinateTestVector j φ x) v = φ x * v j := by
  rw [coordinateTestVector, real_inner_smul_left]
  simp [EuclideanSpace.inner_single_left]

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_VariationalEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

/-- The bounded bilinear energy associated with a measurable real
coefficient field, on actual L² vector fields. -/
def coefficientEnergy (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  (((innerSL ℝ (E := Lp E 2 μ)).flip).comp (coefficientLpCLM A hA hM hAM)).flip

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoefficientExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

/-- Extend a coefficient field by the identity outside the physical domain.
This gives coercivity on the whole integration cell without requiring the
original coefficient to remain elliptic beyond the domain. -/
def identityExtendCoefficient (Ω : Set X) (A : X → E →L[ℝ] E) : X → E →L[ℝ] E := by
  classical
  exact Ω.piecewise A (fun _ ↦ ContinuousLinearMap.id ℝ E)

omit [MeasurableSpace X] in
@[simp] theorem identityExtendCoefficient_of_mem (Ω : Set X) (A : X → E →L[ℝ] E)
    {x : X} (hx : x ∈ Ω) : identityExtendCoefficient Ω A x = A x := by
  classical
  simp [identityExtendCoefficient, hx]

omit [MeasurableSpace X] in
@[simp] theorem identityExtendCoefficient_of_not_mem (Ω : Set X) (A : X → E →L[ℝ] E)
    {x : X} (hx : x ∉ Ω) :
    identityExtendCoefficient Ω A x = ContinuousLinearMap.id ℝ E := by
  classical
  simp [identityExtendCoefficient, hx]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_PeriodicDirichletSublevel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

theorem closure_strict_sublevel_of_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    closure {x | r x < 0} = {x | r x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : r x < 0) ↦ hx.le) (isClosed_le hr.continuous continuous_const)
  · intro x hx
    by_cases hz : r x = 0
    · obtain ⟨v,hv⟩ := OAI.Analysis.PDE.Dirichlet.linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
      have hline : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hr' : DifferentiableAt ℝ r (x+(0 : ℝ) • v) := by
        simpa using hr.differentiable (by norm_num) x
      have hslope : Tendsto (fun t : ℝ ↦ r (x+t • v)/t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ r x v)) := by
        simpa [hz,div_eq_inv_mul] using
          (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hpoint : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hpoint
      filter_upwards [hslope.eventually (eventually_lt_nhds hv),self_mem_nhdsWithin] with t ht htp
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    · exact subset_closure (lt_of_le_of_ne hx hz)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_HigherRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedHigherFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedHigherFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedHigherSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_ThirdLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance closedThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance closedThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometry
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

local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_solutions : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_1_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_solutions_1_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_2 : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_solutions_2 : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance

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

def normalProjection (e x : E) : E := x - inner ℝ e x • e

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

def affineJetConstant (P α : ℝ) : ℝ :=
  1+P+P^2+P^α+P^α*P+P^α*P^2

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

local instance interiorJetFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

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

local instance interiorCutoffFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_JetTransform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual lower jets and their Hölder norms under affine normalization. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gradientPullbackCLM (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip L

@[simp] theorem gradientPullbackCLM_apply (L : E →L[ℝ] E) (v : E →L[ℝ] ℝ) :
    gradientPullbackCLM L v = v.comp L := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def normalProjectionMap (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e

omit [FiniteDimensional ℝ E] in
@[simp] theorem normalProjectionMap_apply (e x : E) :
    normalProjectionMap e x = normalProjection e x := rfl

def normalRegularizationMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (normalProjectionMap e)

omit [FiniteDimensional ℝ E] in
@[simp] theorem normalRegularizationMap_apply (e x : E) :
    normalRegularizationMap e x = (inner ℝ e x, normalProjection e x) := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRegularization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

def boundaryMollifier (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Smoothing at a signed spatial scale. The formula remains meaningful at
zero, where it equals the original datum exactly. -/
def regularizedTrace {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)

theorem integrable_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ h (x - t • y)) :=
    hh.comp (continuous_const.sub (continuous_id.const_smul t))
  have hρ : Continuous ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).continuous_normed
  have hs : HasCompactSupport (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
    exact ((boundaryMollifier m).hasCompactSupport_normed (μ := volume)).mul_right
  exact (hρ.mul hc).integrable_of_hasCompactSupport hs

@[simp] theorem regularizedTrace_zero {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h 0 x = h x := by
  simp only [regularizedTrace, zero_smul, sub_zero, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftFirst
attribute [-simp] _root_.OAI.Analysis.PDE.Schauder.normalProjectionMap_apply _root_.OAI.Analysis.PDE.Schauder.normalRegularizationMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

def regularizedBoundaryLift {m : ℕ} (e : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (inner ℝ e x) ^ 2 / 2 * regularizedTrace h (inner ℝ e x) (normalProjection e x)

@[simp] theorem regularizedBoundaryLift_zero {m : ℕ}
    (e : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    regularizedBoundaryLift e h x = 0 := by
  simp [regularizedBoundaryLift, hx]

end OAI.Analysis.PDE.Schauder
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

local instance returnBoundsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

local instance returnBoundsFirstGroup_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsSecondGroup_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsSecondSpace_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- The four bounds in the local Schauder estimate, imposed only on S. -/
structure SchauderJetBoundsOn (u : E → ℝ) (S : Set E) (α M : ℝ) : Prop where
  value : ∀ x ∈ S, |u x| ≤ M
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M
  second_holder : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ M*‖x-y‖^α

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Flux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual vector flux of a scalar function in orthonormal coordinates. -/
def indexedFlux (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1))

def indexedDivergence (H : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1)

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

def latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i ↦ (d i).isLeft)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem inl_mem_latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) (i : ι) :
    d.symm (Sum.inl i) ∈ latticeCellIndices d := by
  simp [latticeCellIndices]

omit [Fintype ι] [Fintype κ] in
@[simp] theorem inr_not_mem_latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) (i : κ) :
    d.symm (Sum.inr i) ∉ latticeCellIndices d := by
  simp [latticeCellIndices]

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder

def IsCompactLowerFamily {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : I → X →L[ℝ] Y) : Prop :=
  ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] Y) (C : ℝ),
    StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C*‖L x‖) ∧
      Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)

def HasLowerOperatorLimit {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : I → X →L[ℝ] Y) (i : ℕ → I) : Prop :=
  ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] Y) (C : ℝ),
    StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C*‖L x‖) ∧
      Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)

end OAI.Analysis.PDE.Dirichlet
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

local instance jointChartMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) := inferInstance

variable {V E X Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local instance jointChartMapGroup_r7c4be1_1 (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) := inferInstance
/-- Curvature of a composite inverse map, allowing distinct physical,
reference, and chart spaces. -/
def composeChartCurvature (A : E →L[ℝ] X) (B : E →L[ℝ] E →L[ℝ] X)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) : V →L[ℝ] V →L[ℝ] X :=
  ((ContinuousLinearMap.compL ℝ V E X).flip J).comp (B.comp J) +
    ((ContinuousLinearMap.compL ℝ V E X) A).comp K

@[simp] theorem composeChartCurvature_apply
    (A : E →L[ℝ] X) (B : E →L[ℝ] E →L[ℝ] X)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) (v w : V) :
    composeChartCurvature A B J K v w = B (J v) (J w) + A (K v w) := rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_FourthLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance closedFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance closedFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_FourthRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedFourthRegFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedFourthRegFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedFourthRegSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_Equation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact differentiated equations used in the fourth-order bootstrap. -/

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

local instance fourthEquationFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthEquationFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthEquationSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthEquationSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

local instance fourthFieldFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthFieldFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthFieldSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthFieldSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]

def indexedFieldCorrection (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j *
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ T x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ T x (EuclideanSpace.single i 1)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

def indexedFieldCommutator (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  indexedFieldCorrection A u T x -
    indexedNondivergenceOperator (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) u x

end Indexed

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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

local instance coefficientJetCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance coefficientJetCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance

variable {n : ℕ}
local instance coefficientJetMatrixValueGroup :
    NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ))
local instance coefficientJetMatrixValueSpace :
    NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_Density
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance densityFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance densityFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance densityFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance densityFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

local instance fourthBackgroundFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthBackgroundFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthBackgroundSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthBackgroundSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_FieldData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed smooth periodic fields provide bounded Hölder jets before any
unknown solution is chosen. -/
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance fieldDataFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance fieldDataFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance fieldDataSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fieldDataSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fieldDataThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fieldDataThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance flG1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance flS1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
local instance flG2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flG3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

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

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

local instance sourceJetCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance sourceJetCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance sourceJetCLMAdd (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    AddCommGroup (E →L[ℝ] F) := inferInstance
local instance sourceJetCLMModule (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance sourceJetEuclideanAdd : AddCommGroup E := inferInstance
local instance sourceJetEuclideanModule : Module ℝ E := inferInstance
local instance sourceJetScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar2Group_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar2Space_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Group_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Space_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetVector1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceJetVector1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceJetVector2Group_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector2Space_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector3Group_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector3Space_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetScalarFirstAdd : AddCommMonoid (E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalarSecondAdd : AddCommMonoid (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetVectorFirstAdd : AddCommMonoid (E →L[ℝ] E) := inferInstance
local instance sourceJetVectorSecondAdd : AddCommMonoid (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetLeftAdd :
    AddCommMonoid ((Matrix I I ℝ × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) × E) := inferInstance
local instance sourceJetRightAdd :
    AddCommMonoid (((E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) × (E →L[ℝ] ℝ)) := inferInstance

local instance sourceJetLeftSpace_r7c4be1_1 :
    NormedSpace ℝ ((Matrix I I ℝ × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) × E) := inferInstance
local instance sourceJetRightSpace_r7c4be1_1 :
    NormedSpace ℝ (((E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) × (E →L[ℝ] ℝ)) := inferInstance
abbrev FirstFieldJet (I : Type*) [Fintype I] :=
  ((Matrix I I ℝ × (EuclideanSpace ℝ I →L[ℝ] ℝ)) ×
    ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) × EuclideanSpace ℝ I)) ×
    (((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)) ×
      (EuclideanSpace ℝ I →L[ℝ] ℝ))

local instance sourceJetLeftGroup_r7c4be1_1 :
    NormedAddCommGroup ((Matrix I I ℝ × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) × E) := inferInstance
local instance sourceJetRightGroup_r7c4be1_1 :
    NormedAddCommGroup (((E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) × (E →L[ℝ] ℝ)) := inferInstance
local instance sourceJetFullGroup_r7c4be1_1 : NormedAddCommGroup (FirstFieldJet I) := inferInstance
local instance sourceJetFullSpace_r7c4be1_1 : NormedSpace ℝ (FirstFieldJet I) := inferInstance
def firstFieldExpression (z : FirstFieldJet I) : ℝ :=
  z.2.2 z.1.2.2 + ∑ i : I, ∑ j : I, z.1.1.1 i j *
    (z.1.2.1 (EuclideanSpace.single i 1) (z.2.1.1 (EuclideanSpace.single j 1)) +
      z.1.2.1 (EuclideanSpace.single j 1) (z.2.1.1 (EuclideanSpace.single i 1)) +
      z.1.1.2 (z.2.1.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

def firstFieldJet (A : E → Matrix I I ℝ) (u f : E → ℝ) (T : E → E) (x : E) :
    FirstFieldJet I :=
  (((A x, fderiv ℝ u x), (fderiv ℝ (fderiv ℝ u) x, T x)),
    ((fderiv ℝ T x, fderiv ℝ (fderiv ℝ T) x), fderiv ℝ f x))

@[simp] theorem firstFieldExpression_jet (A : E → Matrix I I ℝ)
    (u f : E → ℝ) (T : E → E) (x : E) :
    firstFieldExpression (firstFieldJet A u f T x) =
      OAI.Analysis.PDE.Elliptic.fieldDerivative f T x + indexedFieldCorrection A u T x := rfl

def firstFieldJetDifferential (A : E → Matrix I I ℝ) (u f : E → ℝ)
    (T : E → E) (x : E) : E →L[ℝ] FirstFieldJet I :=
  (((fderiv ℝ A x).prod (fderiv ℝ (fderiv ℝ u) x)).prod
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).prod (fderiv ℝ T x))).prod
      (((fderiv ℝ (fderiv ℝ T) x).prod (fderiv ℝ (fderiv ℝ (fderiv ℝ T)) x)).prod
        (fderiv ℝ (fderiv ℝ f) x))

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

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

local instance secondSourceCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance secondSourceCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local instance sourceExprMatrixValueGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance sourceExprMatrixValueSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance sourceExprScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceExprVector1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceExprVector1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceExprVector2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceExprVector2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceExprMatrixGroup : NormedAddCommGroup (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] (I → I → ℝ)))
local instance sourceExprVector3Group_r7c4be1_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceExprVector3Space_r7c4be1_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceExprMatrixSpace : NormedSpace ℝ (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] (I → I → ℝ)))
local instance sourceExprFirstGroup : NormedAddCommGroup (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceExprFirstSpace : NormedSpace ℝ (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance

local instance sourceExprFirstDualGroup_r7c4be1_1 : NormedAddCommGroup (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
local instance sourceExprFirstDualSpace_r7c4be1_1 : NormedSpace ℝ (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedSpace
def fieldFirstExpression (z : FirstFieldJet I) (v : E) : ℝ :=
  z.1.1.2 (z.2.1.1 v) + z.1.2.1 v z.1.2.2

def fieldSecondExpression (z : FirstFieldJet I) (U : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (v w : E) : ℝ :=
  U v w z.1.2.2 + z.1.2.1 v (z.2.1.1 w) + z.1.2.1 w (z.2.1.1 v) +
    z.1.1.2 (z.2.1.2 v w)

omit [DecidableEq I] in
@[fun_prop] theorem contDiff_fieldFirstExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {v : V → E} (hz : ContDiff ℝ k z) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun x => fieldFirstExpression (z x) (v x)) := by
  unfold fieldFirstExpression
  fun_prop

omit [DecidableEq I] in
@[fun_prop] theorem contDiff_fieldSecondExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {U : V → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    {v w : V → E} (hz : ContDiff ℝ k z) (hU : ContDiff ℝ k U)
    (hv : ContDiff ℝ k v) (hw : ContDiff ℝ k w) :
    ContDiff ℝ k (fun x => fieldSecondExpression (z x) (U x) (v x) (w x)) := by
  unfold fieldSecondExpression
  fun_prop

abbrev SecondFieldRestJet (I : Type*) [Fintype I] :=
  ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ)) ×
    (EuclideanSpace ℝ I × ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)))

local instance sourceExprRestGroup : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceExprRestSpace : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance

def fieldCommutatorExpression (z : FirstFieldJet I) (q : SecondFieldRestJet I) : ℝ :=
  (∑ i : I, ∑ j : I, z.1.1.1 i j *
    (fieldSecondExpression z q.1.1 (EuclideanSpace.single i 1)
        (q.2.2.1 (EuclideanSpace.single j 1)) +
      fieldSecondExpression z q.1.1 (EuclideanSpace.single j 1)
        (q.2.2.1 (EuclideanSpace.single i 1)) +
      fieldFirstExpression z (q.2.2.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) -
    ∑ i : I, ∑ j : I, (q.1.2 q.2.1) i j *
      fieldSecondExpression z q.1.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

@[fun_prop] theorem contDiff_fieldCommutatorExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {q : V → SecondFieldRestJet I}
    (hz : ContDiff ℝ k z) (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (fun x => fieldCommutatorExpression (z x) (q x)) := by
  unfold fieldCommutatorExpression
  fun_prop

abbrev SecondFieldSourceJet (I : Type*) [Fintype I] :=
  (FirstFieldJet I × FirstFieldJet I) × SecondFieldRestJet I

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
local instance sourceBoundMatrixValueGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance sourceBoundMatrixValueSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance sourceBoundScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundVector1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceBoundVector1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceBoundVector2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundVector2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundVector3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundVector3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundMatrixGroup : NormedAddCommGroup (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] (I → I → ℝ)))
local instance sourceBoundMatrixSpace : NormedSpace ℝ (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] (I → I → ℝ)))
local instance sourceBoundFirstGroup : NormedAddCommGroup (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundFirstSpace : NormedSpace ℝ (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundRestGroup : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundRestSpace : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundFullGroup : NormedAddCommGroup (SecondFieldSourceJet I) := inferInstance
local instance sourceBoundFullSpace : NormedSpace ℝ (SecondFieldSourceJet I) := inferInstance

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

def constantDirectional (f : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ f x v

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_TangentExtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

local instance extractionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ClosedExtraction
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

local instance closedExtractionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_NormalClosedJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance closedNormalFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance closedNormalFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance closedNormalSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance closedNormalSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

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

local instance linearizedFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance

abbrev NonlinearJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ)

def nonlinearTwoJet (f : E → ℝ) (x : E) : NonlinearJet E :=
  ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)

local instance linearizedFirstSpace_r7c4be1_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance linearizedSecondGroup_r7c4be1_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedSecondSpace_r7c4be1_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedThirdGroup_r7c4be1_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedThirdSpace_r7c4be1_1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
def differentiatedResidual (F : NonlinearJet E → ℝ) (f : E → ℝ) (v : E)
    (p : NonlinearJet E) : ℝ :=
  fderiv ℝ F (nonlinearTwoJet f p.1.1) ((v,p.1.2),p.2)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_HalfballBootstrap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance halfballBootstrapFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance halfballBootstrapFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance halfballBootstrapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance halfballBootstrapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_CurveTangents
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

local instance curveTangentsFirstGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsFirstSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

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

local instance higherBootstrapFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_InverseJets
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

def inverseFamily (Φ : ℝ × E → E) (t : ℝ) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x

def inverseHessian (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (inverseFamily Φ p.1)) (Φ p)

theorem fderiv_equivariant {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_Shift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cutoffShift (η : E → ℝ) (v : E) (t : ℝ) (x : E) : E := x + (t * η x) • v

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ShiftGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugating a cutoff shift inside a chart, with a physical cutoff to
exclude the irrelevant values of the globally extended inverse chart. -/
def chartShiftDisplacement (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) (x : E) : E :=
  ρ x • (G (cutoffShift η v t (P x)) - G (P x))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_FixedDomainBootstrap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance fixedBootstrapFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_FixedDomainSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

local instance fixedSmoothFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_InteriorRegularity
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

local instance interiorRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance interiorRegularityFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance interiorRegularitySecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_GeometricCurves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance geometricCurvesFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- A genuine smooth family of periodic domain diffeomorphisms near the
identity. This data records only geometry, not any regularity conclusion. -/
structure PeriodicDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : ℝ × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : ℝ, |t| < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × E ↦ inverseFamily map p.1 p.2) {p | |p.1| < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_GeometricFamilies
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance geometricCurvesFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_JetExtraction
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

local instance mixedParamFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Joint_ParameterExtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T H : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Evaluation of a multilinear derivative at fixed directions is bounded linear. -/
def tensorEvaluation (N : ℕ) (v : Fin N → Z) :
    ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i, ‖v i‖) (fun A ↦ by
      change ‖A v‖ ≤ (∏ i, ‖v i‖) * ‖A‖
      simpa only [mul_comm] using A.le_opNorm v)

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_Regularity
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

local instance parameterRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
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
local instance doubleHolder1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Elliptic
end
end


