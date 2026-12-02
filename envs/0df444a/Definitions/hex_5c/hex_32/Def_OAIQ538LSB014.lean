-- Prove2me | Definitions.hex_5c.hex_32.Def_OAIQ538LSB014
-- name    : OAIQ538LSB014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:20:02.769684+00:00
-- url     : https://prove2.me/theorems/5c32090d-f92c-5c05-89e1-4d3891bd7787
-- title:
--   Definitions bundle OAIQ538LSB014 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 371 declarations of OpenAI's Lean: 203 definitions, 3 inductive types or structures, 5 instances and 160 theorems. The definitions and types are `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.physicalValue`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue`, `OAI.Analysis.Fourier.WavePackets.PeriodicLogarithmicRefinement`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.solutionOfPotential`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.descend`, `OAI.Analysis.Fourier.WavePackets.PositivePacketSolvability`, `OAI.Analysis.Fourier.WavePackets.angularChartAxis`, `OAI.Analysis.Fourier.WavePackets.angularChartFamily`, `OAI.Analysis.Fourier.WavePackets.angularChartLinearEquiv`, `OAI.Analysis.Fourier.WavePackets.angularChartRotation`, `OAI.Analysis.Fourier.WavePackets.angularChartSymbol`, `OAI.Analysis.Fourier.WavePackets.angularPacketCompact`, `OAI.Analysis.Fourier.WavePackets.capLinearPhase`, `OAI.Analysis.Fourier.WavePackets.capLinearPhaseCLM`, `OAI.Analysis.Fourier.WavePackets.capLinearPhaseLinear`, `OAI.Analysis.Fourier.WavePackets.capPhaseRemainder`, `OAI.Analysis.Fourier.WavePackets.capWaveFamily`, `OAI.Analysis.Fourier.WavePackets.centeredData`, `OAI.Analysis.Fourier.WavePackets.cubeSpacetimeMeasure`, `OAI.Analysis.Fourier.WavePackets.farWave`, `OAI.Analysis.Fourier.WavePackets.flowInverse`, `OAI.Analysis.Fourier.WavePackets.highCore`, `OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupC2HolderCoordinateSpaceOfNatNatRealOfPredLtDefiningLe_1`, `OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat`, `OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_4`, `OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealC2HolderCoordinateSpaceOfNatNatOfPredLtDefiningLe_1`, `OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat`, `OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_4`, `OAI.Analysis.Fourier.WavePackets.integerLatticeEquiv`, `OAI.Analysis.Fourier.WavePackets.inwardAnnulus`, `OAI.Analysis.Fourier.WavePackets.latticePeriodization`, `OAI.Analysis.Fourier.WavePackets.localizedData`, `OAI.Analysis.Fourier.WavePackets.lowCore`, `OAI.Analysis.Fourier.WavePackets.lowRemainder`, `OAI.Analysis.Fourier.WavePackets.lowWaveAnnulus`, `OAI.Analysis.Fourier.WavePackets.lowWaveFamily`, `OAI.Analysis.Fourier.WavePackets.nearWave`, `OAI.Analysis.Fourier.WavePackets.packetFlowInverse` and 166 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `Fourier_WavePackets_AngularCompact`, `Fourier_WavePackets_AngularGeometry`, `Fourier_WavePackets_AngularRescaling`, `Fourier_WavePackets_Assembly`, `Fourier_WavePackets_CalculusPacketPushbackGeometry`, `Fourier_WavePackets_Cubes`, `Fourier_WavePackets_Dirichlet_Descent`, `Fourier_WavePackets_Dirichlet_Inverse`, `Fourier_WavePackets_Dirichlet_Padding`, `Fourier_WavePackets_Dirichlet_ParameterFamily`, `Fourier_WavePackets_DummyIndependence`, `Fourier_WavePackets_Far`, `Fourier_WavePackets_FlowInverse`, `Fourier_WavePackets_Half_Wave_CapPhase`, `Fourier_WavePackets_Half_Wave_CapSmooth`, `Fourier_WavePackets_Half_Wave_LowAnnulus`, `Fourier_WavePackets_Half_Wave_LowFamily`, `Fourier_WavePackets_Half_Wave_LowKernel`, `Fourier_WavePackets_Half_Wave_LowPartition`, `Fourier_WavePackets_Half_Wave_Modulation`, `Fourier_WavePackets_Homogeneity`, `Fourier_WavePackets_Logarithmic`, `Fourier_WavePackets_Packet_FlowGeometry`, `Fourier_WavePackets_PaddedTrivialization`, `Fourier_WavePackets_PaddingLattice`, `Fourier_WavePackets_ParameterBaseAlgebra`, `Fourier_WavePackets_Periodic`, `Fourier_WavePackets_PeriodicDirichletAssembly`, `Fourier_WavePackets_PeriodicKernel`, `Fourier_WavePackets_Periodization`, `Fourier_WavePackets_PhysicalTrivialization`, `Fourier_WavePackets_QuaternionPadding`, `Fourier_WavePackets_Rough_Packet_Family`, `Fourier_WavePackets_Rough_Packet_Unpadding`, `Fourier_WavePackets_SectorFromPDE`, `Fourier_WavePackets_SectorPacketParameters`, `Fourier_WavePackets_SectorScale`, `Fourier_WavePackets_SpectralPolynomial`, `Fourier_WavePackets_Tail`, `Fourier_WavePackets_TransportRegular`, `Moore_Basic`, `Moore_Derivative`, `Moore_Elliptic`, `Moore_Form`, `Moore_Inverse`, `Moore_Monotone`, `Moore_Normalize`, `Moore_Positive`, `Moore_PositiveInverse`, `Normed_Function_Holder_Banach`, `Normed_Function_Holder_Banach_Interpolation`, `Normed_Function_Holder_Boundary_Gradient_Field`, `Normed_Function_Holder_Boundary_Gradient_Lift`, `Normed_Function_Holder_C2HolderBanach`, `Normed_Function_Holder_C2HolderDirichlet`, `Normed_Function_Holder_C2HolderExt`, `Normed_Function_Holder_C2HolderIsometry`, `Normed_Function_Holder_C2HolderJointBase`, `Normed_Function_Holder_C2HolderJointClosed`, `Normed_Function_Holder_C2HolderJointExtension`, `Normed_Function_Holder_C2HolderJointLinear`, `Normed_Function_Holder_C2HolderPeriodicity`, `Normed_Function_Holder_C2HolderRegularity`, `Normed_Function_Holder_DerivativeBanach`, `Normed_Function_Holder_DirichletFourthExponent`, `Normed_Function_Holder_DirichletFourthSourceHolder`, `Normed_Function_Sobolev_Reflection_Family`, `Normed_Function_Sobolev_WeakFourier`, `PDE_Concentration_AngularAverage`, `PDE_Concentration_AngularCutoff`, `PDE_Concentration_Current`, `PDE_Concentration_CurrentDivergence`, `PDE_Concentration_Cylinder_Average`, `PDE_Concentration_Cylinder_Calculus`, `PDE_Concentration_Cylinder_Coordinates`, `PDE_Concentration_Cylinder_Lower`, `PDE_Concentration_Cylinder_Volume`, `PDE_Concentration_DensityBounds`, `PDE_Concentration_EscapeFunction`, `PDE_Concentration_EuclideanLattice`, `PDE_Concentration_ForwardSymbol`, `PDE_Concentration_FrequencyParameters`, `PDE_Concentration_FullSplit`, `PDE_Concentration_GaussianPhase`, `PDE_Concentration_GaussianPrefactor`, `PDE_Concentration_Input_Integrability`, `PDE_Concentration_InverseSymbol`, `PDE_Concentration_Lattice_Current`, `PDE_Concentration_Lattice_EnergyCell`, `PDE_Concentration_Lattice_Flux`, `PDE_Concentration_Lattice_FluxPullback`, `PDE_Concentration_Lattice_Jacobian`, `PDE_Concentration_Lattice_Unwrap`, `PDE_Concentration_NullHessian`, `PDE_Concentration_OuterRegion`, `PDE_Concentration_Output_Coordinates`, `PDE_Concentration_Packet_Coordinates`, `PDE_Concentration_Packet_EnergyCylinder`, `PDE_Concentration_Packet_Error`, `PDE_Concentration_Packet_Fiber`, `PDE_Concentration_Packet_Frequency`, `PDE_Concentration_Packet_LocalRegularity`, `PDE_Concentration_Packet_Measure`, `PDE_Concentration_Packet_Multiplier`, `PDE_Concentration_Packet_PeriodBasis`, `PDE_Concentration_Packet_Phase`, `PDE_Concentration_Packet_Scaling`, `PDE_Concentration_Packet_Solution`, `PDE_Concentration_PatchVolume`, `PDE_Concentration_Physical_Determinant`, `PDE_Concentration_Physical_LatticeFaces`, `PDE_Concentration_Physical_Lipschitz`, `PDE_Concentration_ProjectedSector`, `PDE_Concentration_Recovery`, `PDE_Concentration_RegularizedDensity`, `PDE_Concentration_Separable`, `PDE_Concentration_SpatialCellL2`, `PDE_Concentration_SpatialHessian`, `PDE_Concentration_SpatialL2`, `PDE_Concentration_TorusPacket`, `PDE_Concentration_WaveBounds`, `PDE_Dirichlet_Boundary_UniformClassical`, `PDE_Dirichlet_C2HolderQuaternion`, `PDE_Dirichlet_CompactLimit`, `PDE_Dirichlet_ComparisonLocal`, `PDE_Dirichlet_ContinuousComparison`, `PDE_Dirichlet_Fourth_CoefficientJet`, `PDE_Dirichlet_Fourth_SourceUniform`, `PDE_Dirichlet_Hessian`, `PDE_Dirichlet_Path_Solution`, `PDE_Dirichlet_Periodic_Comparison`, `PDE_Dirichlet_Periodic_Representatives`, `PDE_Dirichlet_Quaternion`, `PDE_Dirichlet_Rough_Parameter_Pushback`, `PDE_Dirichlet_Translation`, `PDE_Green_ActualSmooth`, `PDE_Green_CellFiber`, `PDE_Green_CombinedDensity`, `PDE_Green_EuclideanCell`, `PDE_Green_FiberCoordinates`, `PDE_Green_Localized_FiberCutoff`, `PDE_Green_Physical_BoundaryTransfer`, `PDE_Green_Physical_CellGeometry`, `PDE_Green_Physical_Change`, `PDE_Green_Physical_Cutoff`, `PDE_Green_Physical_Extension`, `PDE_Green_Physical_Fubini`, `PDE_Green_Physical_FullProjection`, `PDE_Green_Physical_LocalizedCutoff`, `PDE_Green_Physical_Propagation`, `PDE_Green_TimeTest`, `PDE_Green_WeakLaplacian`, `PDE_Schauder_Boundary_Jet_LiftBounded`, `PDE_Schauder_Boundary_Jet_LiftCompact`, `PDE_Schauder_Boundary_Jet_LiftEvaluation`, `PDE_Schauder_Boundary_Jet_LiftRegularization`, `PDE_Schauder_Calculus_Boundary_Coefficient`, `PDE_Schauder_Calculus_Boundary_JetTransform`, `PDE_Schauder_Calculus_PhysicalPushback`, `PDE_Schauder_Calculus_Schauder_BanachData`, `PDE_Schauder_Calculus_Schauder_CutoffOperators`, `PDE_Schauder_Dirichlet_AffineDrift`.
--
--   **Imports.** It imports the bundle `OAIQ538LSB013` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ538LSB005`.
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
import Mathlib.MeasureTheory.Integral.Average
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
import Definitions.hex_4f.hex_48.Def_OAIQ538LSB013

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Tail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- The kernel restricted to the region separated from the wave cone. -/
noncomputable def waveTail (μ : Measure E) (a : E → ℂ) (h T : ℝ) : E → ℂ :=
  {X : E | 3 ≤ ‖X‖}.indicator (semiclassicalWaveKernel μ a h T)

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

/-- The nonzero translated kernels in the periodization remainder. -/
noncomputable def periodizationRemainderTerm {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : integerLattice n) : ℂ :=
  if k = 0 then 0 else semiclassicalWaveKernel μ a h T (z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))

noncomputable def periodizationRemainder {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' k : integerLattice n, periodizationRemainderTerm μ a h T z k

/-- Action of the nonzero periodized copies on an input localized to `10Q`. -/
noncomputable def periodizationError {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a f : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (X : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ Y, periodizationRemainder μ a h T (X - Y) * f Y ∂μ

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

attribute [local instance] OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions
local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩

noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)

/-- The angular frequencies of the physical torus of side `100`. -/
noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k

noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)

/-- Kernel relative to physical Lebesgue measure on a fundamental cube of
side `100`. `UnitAddTorus` is used as the coordinate model `x/100`. -/
noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x

/-- Frequency-localized half-wave on the physical torus of side `100`.
Fourier coefficients use probability Haar measure, cancelling the physical
volume normalization in the convolution formula. -/
noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x

end OAI.Analysis.Fourier.WavePackets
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

attribute [local instance] OAI.Analysis.Fourier.WavePackets.periodicKernelCircleMeasureSpace
local instance periodicKernelCircleHaar_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicKernelCircleProbability_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
/-- Periodization as an actual measurable function on the compact torus. -/
noncomputable def latticePeriodization {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, K (integerVector k + torusRepresentative x)

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularRescaling
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform

def angularChartLinearEquiv {d : ℕ} (γ : ℝ) (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := angularChartRescale γ c
    invFun := angularChartRescale γ⁻¹ (fun i => -γ⁻¹ * c i)
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.add_apply]
        ring
    map_smul' := by
      intro r x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    left_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring
    right_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring }

def angularChartFamily {d : ℕ} (b : Space (d + 1) → ℂ)
    (q : (ℝ × (Fin d → ℝ)) × Space (d + 1)) : ℂ :=
  b (angularChartRescale q.1.1 q.1.2 q.2) *
    (angularGridProduct (fun i => q.2 i.succ / q.2 0) : ℂ)

def angularChartSymbol {d : ℕ} (b : Space (d + 1) → ℂ)
    (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d + 1)) : ℂ :=
  b ξ * (angularGridProduct (fun i => (ξ i.succ / ξ 0 - c i) / γ) : ℂ)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem realHessian_add_smul {m s : ℕ} {f g : CoordinateSpace m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : CoordinateSpace m s) :
    realHessian (fun y ↦ f y + c • g y) x = realHessian f x + c • realHessian g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  apply Matrix.ext
  intro i j
  simp only [realHessian]
  rw [hD, hD₂]
  simp only [realHessian, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]

theorem quaternionHessian_add_smul {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace m s) :
    quaternionHessian e (fun y ↦ f y + c • g y) x =
      quaternionHessian e f x + c • quaternionHessian e g x := by
  simp only [quaternionHessian, realHessian_add_smul hf hg, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_smul]

theorem realHessian_isSymm {m s : ℕ} {f : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hf : ContDiffAt ℝ 2 f x) :
    (realHessian f x).IsSymm := by
  apply Matrix.ext
  intro i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)

theorem realHessian_bilinear {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x v w : CoordinateSpace m s) :
    (∑ i, ∑ j, v i * realHessian f x i j * w j) =
      (fderiv ℝ (fderiv ℝ f) x v) w := by
  have hv : (∑ i, v i • coordinateVector i) = v := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr v
  have hw : (∑ i, w i • coordinateVector i) = w := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr w
  symm
  calc
    (fderiv ℝ (fderiv ℝ f) x v) w =
        (fderiv ℝ (fderiv ℝ f) x (∑ i, v i • coordinateVector i))
          (∑ j, w j • coordinateVector j) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold realHessian
      ring

theorem realHessian_neg_posSemidef_of_localMax {m s : ℕ}
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    (-realHessian f x).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr (realHessian_isSymm hf.contDiffAt)).neg
  · intro z
    let v : CoordinateSpace m s := WithLp.toLp 2 z
    have h := hessian_nonpos_of_localMax hf hmax v
    rw [← realHessian_bilinear f x v v] at h
    have heq : star z ⬝ᵥ (-realHessian f x *ᵥ z) =
        -(∑ i, ∑ j, v i * realHessian f x i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
      simp only [v, mul_assoc]
    rw [heq]
    exact neg_nonneg.mpr h

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Moore_Basic
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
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

theorem quaternionMatrix_zero : quaternionMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

theorem quaternionMatrix_one : quaternionMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

theorem quaternionMatrix_mul (p q : Quaternion ℝ) :
    quaternionMatrix (p * q) = quaternionMatrix p * quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The representation respects the full noncommutative quaternion algebra. -/
def quaternionMatrixHom : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := quaternionMatrix
  map_zero' := quaternionMatrix_zero
  map_one' := quaternionMatrix_one
  map_add' := quaternionMatrix_add
  map_mul' := quaternionMatrix_mul

theorem quaternionMatrix_star (q : Quaternion ℝ) :
    quaternionMatrix (star q) = (quaternionMatrix q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

theorem quaternionMatrix_injective : Function.Injective quaternionMatrix := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hr := congrArg Complex.re h00
  have hi := congrArg Complex.im h00
  have hj := congrArg Complex.re h01
  have hk := congrArg Complex.im h01
  exact Quaternion.ext p q hr hi hj hk

theorem complexify_add {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A + B) = complexify A + complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_add (A i j) (B i j))

theorem complexify_star {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    complexify Aᴴ = (complexify A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_star (A j i))

theorem complexify_injective {m n : Type*} :
    Function.Injective (complexify : Matrix m n (Quaternion ℝ) → _) := by
  intro A B h
  funext i j
  apply quaternionMatrix_injective
  ext a b
  exact congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ => M (i, a) (j, b)) h

theorem complexify_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n (Quaternion ℝ)) (B : Matrix n p (Quaternion ℝ)) :
    complexify (A * B) = complexify A * complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change quaternionMatrixHom (∑ k, A i k * B k j) a b =
    ∑ k : n × Fin 2, quaternionMatrix (A i k.1) a k.2 * quaternionMatrix (B k.1 j) k.2 b
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- Quaternionic Hermitian matrices become complex Hermitian matrices. -/
theorem complexify_isHermitian {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (complexify A).IsHermitian := by
  rw [Matrix.IsHermitian, ← complexify_star, hA]

theorem skewQuaternion_star (q : Quaternion ℝ) :
    skewQuaternion (star q) = -(skewQuaternion q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem pfaffianAlternating_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pfaffianAlternating n M v =
      pfaffian n (of fun i j => v i ⬝ᵥ (M *ᵥ v j)) := by
  simp only [pfaffianAlternating, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    pairProduct_apply, pfaffian, of_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]

theorem pfaffianAlternating_basis (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianAlternating n M (Pi.basisFun ℂ (Fin n × Fin 2)) = pfaffian n M := by
  rw [pfaffianAlternating_apply]
  congr 1
  ext i j
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- General congruence formula for the Pfaffian. It follows from the universal
determinant characterization of alternating top-degree multilinear forms. -/
theorem pfaffian_congruence (n : ℕ)
    (M B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (B * M * Bᵀ) = B.det * pfaffian n M := by
  have hb : (of fun i j => B i ⬝ᵥ (M *ᵥ B j)) = B * M * Bᵀ := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ht := (pfaffianAlternating n M).eq_smul_basis_det
    (Pi.basisFun ℂ (Fin n × Fin 2))
  have he := congrArg (fun f : AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) =>
    f (fun i j => B i j)) ht
  rw [AlternatingMap.smul_apply, pfaffianAlternating_basis, Pi.basisFun_det_apply,
    pfaffianAlternating_apply, hb] at he
  change pfaffian n (B * M * Bᵀ) = pfaffian n M * B.det at he
  exact he.trans (mul_comm _ _)

/-- The block diagonal symplectic matrix in interleaved coordinates. -/
def symplecticMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  of fun i j => if i.1 = j.1 then symplecticUnit i.2 j.2 else 0

theorem complexify_mul_symplectic (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify A * symplecticMatrix n = skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, complexify, symplecticMatrix,
    skewComplexify, skewQuaternion, mul_ite]

theorem symplectic_mul_transpose (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    symplecticMatrix n * (complexify A)ᵀ = complexify Aᴴ * symplecticMatrix n := by
  rw [complexify_mul_symplectic]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, symplecticMatrix, of_apply,
    Matrix.transpose_apply, complexify, skewComplexify, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]
  change (symplecticUnit * (quaternionMatrix (A j i))ᵀ) a b =
    skewQuaternion (star (A j i)) a b
  rw [skewQuaternion_star, skewQuaternion, Matrix.transpose_mul]
  have hj : symplecticUnitᵀ = -symplecticUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplecticUnit]
  rw [hj, Matrix.neg_mul, neg_neg]

/-- Quaternionic Hermitian congruence is carried to ordinary complex
skew-symmetric congruence by the faithful representation. -/
theorem skewComplexify_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    skewComplexify (B * A * Bᴴ) =
      complexify B * skewComplexify A * (complexify B)ᵀ := by
  rw [← complexify_mul_symplectic, complexify_mul, complexify_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← symplectic_mul_transpose]
  rw [← complexify_mul_symplectic n A]
  simp only [Matrix.mul_assoc]

/-- Full quaternionic congruence law for the signed complex Pfaffian polynomial. -/
theorem quaternionic_pfaffian_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    pfaffian n (skewComplexify (B * A * Bᴴ)) =
      (complexify B).det * pfaffian n (skewComplexify A) := by
  rw [skewComplexify_congruence, pfaffian_congruence]

theorem det_symplecticMatrix (n : ℕ) : (symplecticMatrix n).det = 1 := by
  have hk : symplecticMatrix n =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [symplecticMatrix, Matrix.one_apply, ite_mul]
  rw [hk]
  change (Matrix.kroneckerMap (fun x y : ℂ => x * y)
    (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit).det = 1
  have hd := Matrix.det_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit
  have hj : symplecticUnit.det = 1 := by norm_num [symplecticUnit, Matrix.det_fin_two]
  simpa only [Matrix.det_one, hj, one_pow, mul_one] using hd

/-- The determinant of the faithful complex representation is real. -/
theorem complexify_det_real (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).det.im = 0 := by
  have h := congrArg Matrix.det (symplectic_mul_transpose n A)
  rw [Matrix.det_mul, Matrix.det_mul, complexify_star, Matrix.det_conjTranspose,
    Matrix.det_transpose, det_symplecticMatrix, one_mul, mul_one] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- The real signed Moore polynomial obeys the expected congruence law. -/
theorem mooreDet_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * A * Bᴴ) = (complexify B).det.re * mooreDet n A := by
  unfold mooreDet
  rw [quaternionic_pfaffian_congruence, Complex.mul_re, complexify_det_real,
    zero_mul, sub_zero]

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The full first variation of the signed Moore determinant. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- The polynomial differential differentiates every entrywise differentiable
matrix path; the path parameter is real but the entries may be complex. -/
theorem hasDerivAt_pfaffian_path (n : ℕ)
    (M : ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => pfaffian n (M s)) (pfaffianDifferential n (M t) N) t := by
  unfold pfaffian pfaffianDifferential
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => h (σ (i, 0)) (σ (i, 1))))

/-- Full quaternionic first variation along every entrywise differentiable path. -/
theorem hasDerivAt_mooreDet_path (n : ℕ)
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    HasDerivAt (fun s => mooreDet n (A s)) (mooreDifferential n (A t) D) t := by
  have hsk : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => skewComplexify (A s) i j) (skewComplexify D i j) t := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact (skewQuaternionEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pfaffian_path n (fun s => skewComplexify (A s)) (skewComplexify D) t hsk)

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Normalize
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normalization of the Pfaffian on a standard symplectic matrix. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

theorem symplecticUnit_perm (ρ : Equiv.Perm (Fin 2)) :
    symplecticUnit (ρ 0) (ρ 1) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hu : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs, Fintype.card_perm]
  have hm : ρ ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [hu]
    exact Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;>
    simp [symplecticUnit, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

theorem pairPermutation_summand (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    ((Equiv.Perm.sign (pairPermutation n τ ρ) : ℤ) : ℂ) *
      (∏ i : Fin n, symplecticMatrix n
        (pairPermutation n τ ρ (i, 0)) (pairPermutation n τ ρ (i, 1))) = 1 := by
  simp only [pairPermutation_apply, symplecticMatrix, of_apply, ite_true, if_true,
    symplecticUnit_perm, pairPermutation_sign, Units.coe_prod, Int.cast_prod]
  rw [← Finset.prod_mul_distrib]
  have hunit (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  simp [hunit]

/-- The explicit factorial normalization gives Pfaffian one on the standard
symplectic form in every dimension. -/
theorem pfaffian_symplecticMatrix (n : ℕ) : pfaffian n (symplecticMatrix n) = 1 := by
  classical
  let term (σ : Equiv.Perm (Fin n × Fin 2)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin n, symplecticMatrix n (σ (i, 0)) (σ (i, 1))
  have hz (σ : Equiv.Perm (Fin n × Fin 2)) (hσ : ¬ PreservesPairs n σ) : term σ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [symplecticMatrix, hi]
  have hsum : (∑ σ, term σ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)),
        term (pairPermutation n p.1 p.2) := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (PreservesPairs n), term σ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hσ
        apply hz
        simpa using hσ
      _ = _ := by
        symm
        refine Finset.sum_bij (fun p _ => pairPermutation n p.1 p.2) ?_ ?_ ?_ ?_
        · intro p _
          simp [pairPermutation_preserves]
        · intro p _ q _ hpq
          exact pairPermutation_injective n hpq
        · intro σ hσ
          have hp : PreservesPairs n σ := (Finset.mem_filter.mp hσ).2
          obtain ⟨τ, ρ, h⟩ := exists_pairPermutation n σ hp
          exact ⟨(τ, ρ), Finset.mem_univ _, h⟩
        · intro p _
          rfl
  unfold pfaffian
  change (2 ^ n * (n.factorial : ℂ))⁻¹ * (∑ σ, term σ) = 1
  rw [hsum]
  have hterm (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2))) :
      term (pairPermutation n p.1 p.2) = 1 := pairPermutation_summand n p.1 p.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
  norm_num only [Nat.factorial_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem complexify_one (n : ℕ) :
    complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]

/-- The signed Moore determinant has the standard identity normalization. -/
theorem mooreDet_identity (n : ℕ) :
    mooreDet n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  unfold mooreDet
  rw [← complexify_mul_symplectic, complexify_one, Matrix.one_mul,
    pfaffian_symplecticMatrix]
  rfl

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Inverse
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Infinitesimal congruence and inverse linearization of the Moore determinant. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

theorem quaternionMatrix_real_smul (s : ℝ) (q : Quaternion ℝ) :
    quaternionMatrix (s • q) = s • quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

theorem complexify_real_smul {I J : Type*} (s : ℝ) (A : Matrix I J (Quaternion ℝ)) :
    complexify (s • A) = s • complexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_real_smul s (A i j))

theorem complexify_trace_real (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).trace.re = 2 * ∑ i : Fin n, (A i i).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, complexify, quaternionMatrix,
    Finset.mul_sum, two_mul]

/-- Differentiate the exact congruence law at the identity. This identity is
valid without positivity or invertibility assumptions. -/
theorem mooreDifferential_congruence (n : ℕ)
    (A E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (E * A + A * Eᴴ) =
      (complexify E).trace.re * mooreDet n A := by
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s => 1 + s • E
  have hB0 : B 0 = 1 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0 := by
    intro i j
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j +
      s • E i j) (E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (E i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hBA : ∀ i j, HasDerivAt (fun s => (B s * A) i j) ((E * A) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul B (fun _ => A) E 0 0 hB
      (fun i j => hasDerivAt_const 0 (A i j))
    simpa only [hB0, Matrix.mul_zero, add_zero] using h
  have hF : ∀ i j, HasDerivAt (fun s => (B s * A * (B s)ᴴ) i j)
      ((E * A + A * Eᴴ) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul (fun s => B s * A) (fun s => (B s)ᴴ)
      (E * A) Eᴴ 0 hBA (hasDerivAt_quaternionMatrix_star B E 0 hB)
    simpa only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h
  have hm := hasDerivAt_mooreDet_path n (fun s => B s * A * (B s)ᴴ) (E * A + A * Eᴴ) 0 hF
  simp only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hm
  have hCB (s : ℝ) : complexify (B s) = 1 + s • complexify E := by
    dsimp only [B]
    rw [complexify_add, complexify_one, complexify_real_smul]
  have hC : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => complexify (B s) i j) (complexify E i j) 0 := by
    intro i j
    simp only [hCB]
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j +
      s • complexify E i j) (complexify E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (complexify E i j)).const_add
      ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hd := hasDerivAt_complexDet_identity (fun s => complexify (B s)) (complexify E) 0
    (by rw [hB0, complexify_one]) hC
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (mooreDet n A)
  have hf : (fun s => mooreDet n (B s * A * (B s)ᴴ)) =
      fun s => (complexify (B s)).det.re * mooreDet n A := by
    funext s
    exact mooreDet_congruence n A (B s)
  rw [hf] at hm
  exact hm.unique hr

theorem quaternionRealTrace_mul_comm (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (∑ i, ((A * B) i i).re) = ∑ i, ((B * A) i i).re := by
  have h := congrArg Complex.re (Matrix.trace_mul_comm (complexify A) (complexify B))
  rw [← complexify_mul, ← complexify_mul, complexify_trace_real, complexify_trace_real] at h
  linarith

/-- The exact inverse-trace linearization on the Hermitian locus. `C` is an
explicit two-sided inverse of `A`, avoiding any commutative-matrix inverse
convention for quaternionic matrices. -/
theorem mooreDifferential_inverse (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAC : A * C = 1) (hCA : C * A = 1) :
    mooreDifferential n A D = mooreDet n A * ∑ i, ((C * D) i i).re := by
  have hAe : Aᴴ = A := hA
  have hDe : Dᴴ = D := hD
  have hCe : Cᴴ = C := by
    have hleft : Cᴴ * A = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hAe] using
        congrArg Matrix.conjTranspose hAC
    calc
      Cᴴ = Cᴴ * (A * C) := by rw [hAC, Matrix.mul_one]
      _ = (Cᴴ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  let E : Matrix (Fin n) (Fin n) (Quaternion ℝ) := (1 / 2 : ℝ) • (D * C)
  have hEL : E * A = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hCA, Matrix.mul_one]
  have hER : A * Eᴴ = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_mul, hCe, hDe,
      Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hE : E * A + A * Eᴴ = D := by
    rw [hEL, hER, ← add_smul]
    norm_num
  have htrace : (complexify E).trace.re = ∑ i, ((C * D) i i).re := by
    rw [complexify_trace_real]
    calc
      2 * ∑ i : Fin n, (E i i).re = 2 * ∑ i : Fin n, (1 / 2 : ℝ) * ((D * C) i i).re := rfl
      _ = ∑ i : Fin n, ((D * C) i i).re := by rw [← Finset.mul_sum]; ring
      _ = _ := quaternionRealTrace_mul_comm n D C
  have h := mooreDifferential_congruence n A E
  rw [hE, htrace] at h
  exact h.trans (mul_comm _ _)

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Elliptic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity of the Moore linearization through the faithful representation. -/

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped MatrixOrder ComplexOrder

theorem isHermitian_of_complexify {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (complexify A).IsHermitian) : A.IsHermitian := by
  apply complexify_injective
  rw [complexify_star]
  exact hA

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Quaternion
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix MatrixOrder

theorem quaternionForm_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : quaternionForm (A + B) z =
      quaternionForm A z + quaternionForm B z := by
  simp [quaternionForm, mul_add, add_mul, Finset.sum_add_distrib]

theorem quaternionForm_sum {m : ℕ} {ι : Type*} (t : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) (Quaternion ℝ)) (z : Fin m → Quaternion ℝ) :
    quaternionForm (∑ k ∈ t, A k) z = ∑ k ∈ t, quaternionForm (A k) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [quaternionForm]
  | @insert k t hk ih => simp [hk, quaternionForm_add, ih]

theorem hessianMap_sum {m s : ℕ} {ι : Type*} (t : Finset ι)
    (e : Fin s → Quaternion ℝ) (A : ι → Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (∑ k ∈ t, A k) = ∑ k ∈ t, OAI.Analysis.Calculus.Quaternion.hessianMap e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap]
  | @insert k t hk ih => simp [hk, OAI.Analysis.Calculus.Quaternion.hessianMap_add, ih]

theorem quaternionForm_outer_nonneg {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (quaternionForm (OAI.Analysis.Calculus.Quaternion.outer g) z).re := by
  simpa only [quaternionForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using OAI.Analysis.Calculus.Quaternion.outer_quadratic_nonneg g z

/-- The quaternionic Hessian map preserves positivity of a real Hessian. -/
theorem hessianMap_nonneg {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (quaternionForm (OAI.Analysis.Calculus.Quaternion.hessianMap e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, hessianMap_sum]
  have hrow (k : Fin m × Fin s) :
      OAI.Analysis.Calculus.Quaternion.hessianMap e (Matrix.of (fun i j ↦ C k i * C k j)) =
        OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i)) := OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [quaternionForm_sum]
  have hre : (∑ k, quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z).re =
      ∑ k, (quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z
    change (∑ k, F k).re = ∑ k, (F k).re
    generalize (Finset.univ : Finset (Fin m × Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih => simp [hk, ih]
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦ quaternionForm_outer_nonneg _ _

end OAI.Analysis.PDE.Dirichlet
end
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
open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

/-- The first column of the complex representation identifies a quaternion vector with
the full complex vector space of twice the dimension. -/
def complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) : Fin n × Fin 2 → ℂ :=
  fun i ↦ quaternionMatrix (z i.1) i.2 0

@[simp] theorem complexVector_quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) :
    complexVector (quaternionVector v) = v := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionVector, quaternionMatrix]

@[simp] theorem quaternionVector_complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) :
    quaternionVector (complexVector z) = z := by
  funext i
  ext <;> simp [complexVector, quaternionVector, quaternionMatrix]

@[simp] theorem complexVector_zero (n : ℕ) : complexVector (0 : Fin n → Quaternion ℝ) = 0 := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionMatrix]

@[simp] theorem quaternionVector_zero (n : ℕ) :
    quaternionVector (0 : Fin n × Fin 2 → ℂ) = 0 := by
  funext i
  ext <;> simp [quaternionVector]

theorem complexVector_injective (n : ℕ) :
    Function.Injective (complexVector (n := n)) :=
  Function.LeftInverse.injective quaternionVector_complexVector

theorem quaternionVector_injective (n : ℕ) :
    Function.Injective (quaternionVector (n := n)) :=
  Function.LeftInverse.injective complexVector_quaternionVector

theorem quaternionMatrix_triple_entry (p q r : Quaternion ℝ) :
    quaternionMatrix (star p * q * r) 0 0 =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star (quaternionMatrix p a 0) * quaternionMatrix q a b * quaternionMatrix r b 0 := by
  rw [quaternionMatrix_mul, quaternionMatrix_mul, quaternionMatrix_star]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Exact complex-valued quadratic-form identity, before taking real parts. -/
theorem complexVector_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z =
      quaternionMatrix (OAI.Analysis.PDE.Dirichlet.quaternionForm A z) 0 0 := by
  change _ = quaternionMatrixHom (∑ i, ∑ j, star (z i) * A i j * z j) 0 0
  simp only [map_sum, Matrix.sum_apply]
  change _ = ∑ i, ∑ j, quaternionMatrix (star (z i) * A i j * z j) 0 0
  simp only [quaternionMatrix_triple_entry]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    complexVector, complexify, Pi.star_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem complexVector_quadratic_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    (star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z).re =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  rw [complexVector_quadratic]
  rfl

/-- Positivity in the complex representation is precisely positivity of the original
quaternionic form, not an additional analytic assumption. -/
theorem complexify_posSemidef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosSemidef ↔ ∀ z, 0 ≤ (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  constructor
  · intro h z
    have hz := h.dotProduct_mulVec_nonneg (complexVector z)
    have hre := (Complex.nonneg_iff.mp hz).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexify_isHermitian hA) ?_
    intro v
    apply Complex.nonneg_iff.mpr
    constructor
    · have hz := h (quaternionVector v)
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm

theorem complexify_posDef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosDef ↔ ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  constructor
  · intro h z hz
    have hcz : complexVector z ≠ 0 := by
      intro heq
      exact hz ((complexVector_injective n) (heq.trans (complexVector_zero n).symm))
    have hq := h.dotProduct_mulVec_pos hcz
    have hre := (Complex.pos_iff.mp hq).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (complexify_isHermitian hA) ?_
    intro v hv
    have hqv : quaternionVector v ≠ 0 := by
      intro heq
      exact hv ((quaternionVector_injective n) (heq.trans (quaternionVector_zero n).symm))
    apply Complex.pos_iff.mpr
    constructor
    · have hz := h (quaternionVector v) hqv
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm

/-- A nonnegative real coordinate Hessian produces a nonnegative quaternionic
Hessian also in the faithful representation used to linearize the determinant. -/
theorem complexify_hessianMap_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    (complexify (OAI.Analysis.Calculus.Quaternion.hessianMap e H)).PosSemidef := by
  apply (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e H (show H.IsSymm by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.isHermitian))).mpr
  exact OAI.Analysis.PDE.Dirichlet.hessianMap_nonneg e hH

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

theorem quaternionForm_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionForm A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]

theorem quaternionMulVec_injective_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) : Function.Injective A.mulVec := by
  change Function.Injective (quaternionMulVecLinear A)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  have hp := hpos z hne
  have hz' : A *ᵥ z = 0 := hz
  rw [quaternionForm_eq_dotProduct, hz'] at hp
  simp at hp

/-- The inverse is constructed from surjectivity of real-linear multiplication;
no commutative determinant or quaternionic spectral theorem is assumed. -/
theorem exists_quaternion_inverse_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 := by
  have hi := quaternionMulVec_injective_of_pos A hpos
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  have hAC : A * C = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv (Pi.single j 1)) i
    change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
    change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨C, hAC, ?_⟩
  have he : A * (C * A) = A * 1 := by rw [← Matrix.mul_assoc, hAC, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  apply congrFun (hi (a₁ := fun k ↦ (C * A) k j) (a₂ := fun k ↦ (1 : Matrix _ _ _) k j) ?_) i
  funext k
  exact congrFun (congrFun he k) j

theorem exists_quaternion_inverse_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 :=
  exists_quaternion_inverse_of_pos A
    ((complexify_posDef_iff (isHermitian_of_complexify hA.isHermitian)).mp hA)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Positive
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity of the signed Moore determinant on the entire positive cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem complexify_sub {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A - B) = complexify A - complexify B := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
    (quaternionMatrixHom.map_sub (A i j) (B i j))

/-- The inverse-trace differential with the inverse expressed entirely in the
ordinary complex representation. No inverse witness remains in the statement. -/
theorem mooreDifferential_eq_complex_inverse {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : D.IsHermitian) :
    mooreDifferential n A D = mooreDet n A *
      (((complexify A)⁻¹ * complexify D).trace.re / 2) := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  have hi : (complexify A)⁻¹ = complexify C := by
    apply Matrix.inv_eq_right_inv
    rw [← complexify_mul, hAC, complexify_one]
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    hD hAC hCA, hi, ← complexify_mul, complexify_trace_real]
  ring

/-- The Pfaffian-defined, signed Moore determinant is strictly positive for
every positive definite quaternionic Hermitian matrix, in every dimension. -/
theorem mooreDet_pos_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    0 < mooreDet n A := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (isHermitian_of_complexify hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : complexify (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • complexify A := by
    simp only [B, D, complexify_add, complexify_real_smul, complexify_sub, complexify_one,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (B t)).PosDef := by
    rw [hBform]
    exact complex_posDef_segment_identity hA ht
  have hBcont : Continuous (fun t ↦ complexify (B t)) := by
    simp_rw [hBform]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let c : ℝ → ℝ := fun t ↦ (((complexify (B t))⁻¹ * complexify D).trace.re / 2)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hi : ContinuousAt (fun s : ℝ ↦ (complexify (B s))⁻¹) t :=
      (continuousAt_complex_matrix_inverse (hBpos t ht)).comp
        (f := fun s : ℝ ↦ complexify (B s)) hBcont.continuousAt
    have htrace : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace) t := by
      exact continuous_id.matrix_trace.continuousAt.comp
        (f := fun s : ℝ ↦ (complexify (B s))⁻¹ * complexify D) (hi.mul continuousAt_const)
    have hr : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace.re) t :=
      Complex.continuous_re.continuousAt.comp
        (f := fun s : ℝ ↦ ((complexify (B s))⁻¹ * complexify D).trace) htrace
    exact (hr.div_const 2).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ mooreDet n (B s)) (c t * mooreDet n (B t)) t := by
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ B s i j) (D i j) t := by
      convert! (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (D i j)) using 1
      all_goals try with_reducible_and_instances rfl
      simp
    convert! hasDerivAt_mooreDet_path n B D t hentry using 1
    all_goals try with_reducible_and_instances rfl
    rw [mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD]
    exact mul_comm _ _
  have hp := positive_of_scalar_linear_ode hc hder
    (show 0 < mooreDet n (B 0) by simp [B, mooreDet_identity])
  simpa [B, D] using hp

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Monotone
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict ellipticity and determinant monotonicity on the positive cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem complexify_zero {m n : Type*} :
    complexify (0 : Matrix m n (Quaternion ℝ)) = 0 := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) quaternionMatrix_zero

theorem mooreDifferential_pos_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) (hD0 : D ≠ 0) :
    0 < mooreDifferential n A D := by
  rw [mooreDifferential_eq_complex_inverse A D hA (isHermitian_of_complexify hD.isHermitian)]
  apply mul_pos (mooreDet_pos_of_complexify_posDef A hA)
  apply div_pos _ (by norm_num)
  apply complex_trace_mul_pos hA.inv hD
  intro he
  apply hD0
  apply complexify_injective
  exact he.trans complexify_zero.symm

theorem hasDerivAt_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ mooreDet n (A + s • D)) (mooreDifferential n (A + t • D) D) t := by
  apply hasDerivAt_mooreDet_path
  intro i j
  convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
  all_goals try with_reducible_and_instances rfl
  simp

/-- Strict determinant increase for every nonzero positive semidefinite direction. -/
theorem mooreDet_lt_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) (hBA : B ≠ A) :
    mooreDet n A < mooreDet n B := by
  let D := B - A
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hBA
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_pos_of_posDef _ _ (hpos t (interior_subset ht)) hD hD0)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_lt_one

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Current
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff ComplexOrder

variable {d : ℕ} {ι : Type*} [Fintype ι]

local instance instContinuousENormMatrixIndexQuaternionReal : ContinuousENorm (Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Unwrap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current

def latticeIntegerVector {d : ℕ} (k : Option (Fin d) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (k i : ℝ))

def latticeWrap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d := R (spatialCubeVector (OAI.Analysis.Calculus.Current.wrapSpatial d (R.symm x)))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentDivergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

/-- The derivative tensor obtained by rotating both the independent
variables and the two matrix indices. -/
noncomputable def rotatedCurrentDerivative {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (p : Fin n × Fin s) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  ∑ c, R c p.1 • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, p.2) * OAI.Analysis.PDE.Dirichlet.realLift R)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullHessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

def nullImaginaryProjection (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (OAI.Analysis.Calculus.Current.Index d → ℂ) :=
  (ContinuousLinearMap.snd ℝ (OAI.Analysis.Calculus.Current.Index d → ℝ) (OAI.Analysis.Calculus.Current.Index d → ℂ)).comp (nullCoordinateProjection d)

end OAI.Analysis.PDE.Concentration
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

theorem measurePreserving_euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) : MeasurePreserving (euclideanCoordinates c) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) c).comp
    (PiLp.volume_preserving_ofLp ι)
  simpa only [euclideanCoordinates] using! h

theorem isBounded_euclidean_cell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) :
    Bornology.IsBounded (euclideanCoordinates c ⁻¹' Icc a b) := by
  apply (isCompact_Icc.image (euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨euclideanCoordinates c x, hx, (euclideanCoordinates c).symm_apply_apply x⟩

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

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

def timeProjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s where
  toFun x := WithLp.toLp 2 (fun p => x (0, p.2))
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl

def timeProjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s :=
  (timeProjectionLinear n s).toContinuousLinearMap

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_WeakLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weak extended-time Laplacian identity for the determinant energy density. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

def spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  u x * ∫ t in (0 : ℝ)..1, OAI.LinearAlgebra.Moore.mooreDet n
    ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix Fin.succ Fin.succ)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_FiberCoordinates
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Measure-preserving separation of the extended-time block from spatial fibers. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

def timeSpaceEquiv (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ᵐ
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s :=
  (MeasurableEquiv.toLp 2 ((Fin (n + 1) × Fin s) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.toLp 2 ((Fin 1 × Fin s) → ℝ)).prodCongr
      (MeasurableEquiv.toLp 2 ((Fin n × Fin s) → ℝ)))

theorem measurePreserving_timeSpaceEquiv (n s : ℕ) :
    MeasurePreserving (timeSpaceEquiv n s) := by
  exact (((PiLp.volume_preserving_ofLp (Fin (n + 1) × Fin s)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((PiLp.volume_preserving_toLp (Fin 1 × Fin s)).prod
      (PiLp.volume_preserving_toLp (Fin n × Fin s)))

theorem timeSpaceEquiv_fst (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    (timeSpaceEquiv n s x).1 = timeProjection n s x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (0, α)) = x (0, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

theorem timeSpaceEquiv_snd_apply (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (α : Fin s) :
    (timeSpaceEquiv n s x).2 (i, α) = x (i.succ, α) := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (i.succ, α)) = x (i.succ, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

theorem timeSpaceEquiv_symm_apply (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpaceEquiv n s).symm (z, y) = fiberEmbedding n s z y := by
  apply (timeSpaceEquiv n s).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [timeSpaceEquiv_fst]
    ext ⟨i, α⟩
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [timeProjection, timeProjectionLinear, fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]
  · ext ⟨i, α⟩
    rw [timeSpaceEquiv_snd_apply]
    simp [fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]

theorem timeProjection_fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : timeProjection n s (fiberEmbedding n s z y) = z := by
  rw [← timeSpaceEquiv_fst, ← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]

theorem continuous_fiberEmbedding (n s : ℕ) :
    Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => fiberEmbedding n s p.1 p.2) := by
  have ht : Continuous (timeInjection n s) := by
    unfold timeInjection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) × Fin s => ℝ)).comp
    apply continuous_pi
    intro p
    refine Fin.cases ?_ (fun i => ?_) p.1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 1 × Fin s => ℝ) (0, p.2)
    · exact continuous_const
  exact (ht.comp continuous_fst).add ((spatialInjection n s).continuous.comp continuous_snd)

/-- Fubini for the actual extended-time and spatial coordinates. -/
theorem integral_fiberEmbedding {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : Integrable f) :
    (∫ x, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
      f (fiberEmbedding n s z y) := by
  have hmp := (measurePreserving_timeSpaceEquiv n s).symm
  have hi : Integrable (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      f ((timeSpaceEquiv n s).symm p)) := hmp.integrable_comp_of_integrable hf
  calc
    _ = ∫ p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s, f ((timeSpaceEquiv n s).symm p) :=
      (hmp.integral_comp (timeSpaceEquiv n s).symm.measurableEmbedding f).symm
    _ = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
        f ((timeSpaceEquiv n s).symm (z, y)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod _ hi
    _ = _ := by simp only [timeSpaceEquiv_symm_apply]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CellFiber
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Moving fibers of periodic cells and the determinant-energy identity. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

theorem integral_set_fibers {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : IntegrableOn f S) :
    (∫ x in S, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s,
      ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [← integral_indicator hS,
    integral_fiberEmbedding ((integrable_indicator_iff hS).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : Continuous (fun y => fiberEmbedding n s z y) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  rw [← integral_indicator (hS.preimage hz.measurable)]
  apply integral_congr_ae
  filter_upwards [] with y
  rfl

theorem integral_set_time_weight {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (ρ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (hf : IntegrableOn (fun x => ρ (timeProjection n s x) * f x) S) :
    (∫ x in S, ρ (timeProjection n s x) * f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ρ z *
        ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [integral_set_fibers hS hf]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeProjection_fiberEmbedding]
  rw [integral_const_mul]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CombinedDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The combined determinant/current fiber energy and its elementary regularity. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

def combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  -u x * (A x 0 0).re + lam⁻¹ * spatialPencilEnergyDensity e B u x

def setFiberCombinedEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S, combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)

end OAI.Analysis.PDE.Green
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

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current

theorem physical_defining_coordinates {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q =
      100 * (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) - 1 := by
  unfold OAI.Analysis.Calculus.Current.physicalFiberDefining OAI.Analysis.Calculus.Current.fiberDefining
  simp only [Fintype.sum_option, OAI.Analysis.Calculus.Current.fiberMap, OAI.Analysis.Calculus.Current.physicalFiberCoordinates]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow]
  norm_num
  rw [← Finset.sum_div]
  ring

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Fubini
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the real-coordinate fiber volume with the physical
periodic real / complex spatial volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff

def physicalSpatialFiber (d : ℕ) (a : ℝ) (τ : ℂ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :=
  (physicalSpatialEquiv d) ⁻¹'
    (Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ActualSmooth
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

def physicalEnergyCell (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {v | (timeSpaceEquiv (d + 1) 3 v).2 ∈
    physicalSpatialFiber d a (energyComplexTime (timeSpaceEquiv (d + 1) 3 v).1)}

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Extension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth global extensions of the actual physical fiber geometry.  The
extensions preserve the exact sublevel sets; every quantitative estimate is
taken on the original sublevel, where their germs are unchanged. -/

open Set Filter
open scoped Topology

namespace OAI.Analysis.PDE.Green

open OAI.Analysis.Calculus.Current

theorem exists_physical_global_extensions {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  let K : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1}
  have hK : IsCompact K := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 1 le_rfl
  have hU := OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain (d := d) τ
  have hKU : K ⊆ OAI.Analysis.Calculus.Current.physicalRegularDomain τ := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
  obtain ⟨R, hR, hReq, hRneg, hRnonpos⟩ :=
    exists_global_sublevel_extension (k := (3 : ℕ∞)) hU
      ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).of_le (by norm_num))
      (show (0 : ℝ) ≤ 1 by norm_num) hK hKU
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact (k := (3 : ℕ∞)) hK hU hKU
  let V := fun q => χ q • OAI.Analysis.Calculus.Current.physicalRadialField (d := d) τ q
  have hV : ContDiff ℝ 3 V := contDiff_cutoff_smul hU hχ hχzero
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalRadialField (d := d) τ).of_le (by norm_num))
  refine ⟨R, V, hR, hV, ?_, hRneg, hRnonpos⟩
  intro q hq
  refine ⟨hReq q hq, ?_⟩
  have hqK : q ∈ K := hq.trans (by norm_num)
  filter_upwards [hχone q hqK] with p hp
  simp only [V, hp, one_smul]

/-- The extension constants depend only on dimension, not on the small fiber
scale or on time within the source strip. -/
theorem exists_physical_bounded_extensions (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ q, R q ≤ 0 →
        1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
        ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28) := by
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.Calculus.Current.physicalRadialField_uniform_bounds d
  refine ⟨C, hC, ?_⟩
  intro a τ ha ht ht'
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos⟩ :=
    exists_physical_global_extensions (d := d) a τ ha ht
  refine ⟨R, V, hR, hV, heq, hneg, hnonpos, ?_⟩
  intro q hq
  have hq' := (hnonpos q).mp hq
  obtain ⟨heR, heV⟩ := heq q hq'
  have hRq := heR.eq_of_nhds
  have hVq := heV.eq_of_nhds
  have hdR : fderiv ℝ R q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q := heR.fderiv_eq
  have hdV : fderiv ℝ V q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalRadialField τ) q := heV.fderiv_eq
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq'.trans (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdR, hRq, hVq]
    exact OAI.Analysis.Calculus.Current.physical_radial_transverse_coefficient a τ q hreg.1 hq'
  · rw [hdV]
    exact (hbound a τ q ha ht ht' hq').2
  · rw [hRq, Real.norm_eq_abs]
    exact abs_le.mpr ⟨OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ q,
      hq'.trans (by norm_num)⟩
  · have hb := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ q ha ht
      (hq'.trans (show (0 : ℝ) ≤ 1 by norm_num))
    linarith

end OAI.Analysis.PDE.Green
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

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- This is the uniform cutoff mass for the original rational defining function,
not an estimate assuming a geometric bound on its level sets. -/
theorem exists_uniform_physical_cutoff_bound (d : ℕ)
    (c : (Option (Fin d) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (complexSpatialProjection c x)) k) ≤ M := by
  obtain ⟨C, hC, hCbound⟩ := exists_physical_bounded_extensions d
  obtain ⟨S, hS0, hS⟩ := exists_transitionSlope_bound
  let M := ((m + 1 : ℝ) * (2 * C) + S) * boxVolume (physicalBoxLower c) (physicalBoxUpper c)
  have hvol : 0 ≤ boxVolume (physicalBoxLower c) (physicalBoxUpper c) :=
    integral_nonneg (fun _ => by norm_num)
  refine ⟨M, mul_nonneg (by positivity) hvol, ?_⟩
  intro a τ ha ht ht' k
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hgeom⟩ := hCbound a τ ha ht ht'
  have hw (q : Option (Fin d) → ℂ) :
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q) k =
        normalCutoffWeight (R q) k := by
    by_cases hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0
    · rw [((heq q (le_of_lt hq)).1).eq_of_nhds]
    · rw [normalCutoffWeight_zero (le_of_not_gt hq), normalCutoffWeight_zero
        (le_of_not_gt (fun h => hq ((hneg q).mp h)))]
  calc
    _ = ∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (R (complexSpatialProjection c x)) k :=
      setIntegral_congr_fun measurableSet_Icc (fun x _ => hw _)
    _ ≤ M := physical_extension_cutoff_bound c hR hV hC.le hS hgeom k

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_CellGeometry
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual physical fiber as a regular sublevel in a rectangular periodic
cell. The rational defining function is replaced only outside its closed
sublevel; no boundary chart or defining-function regularity is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

theorem physical_euclideanCoordinates_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (j : Fin (m + 1)) :
    euclideanCoordinates c x j = x (c.symm j) := by
  obtain ⟨i, rfl⟩ := c.surjective j
  simp [euclideanCoordinates, ContinuousLinearEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply_apply]

theorem complexSpatialProjection_euclidean {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    complexSpatialProjection (physicalOptionCoordinates c) (euclideanCoordinates c x) =
      physicalSpatialProjection d x := by
  ext i
  simp [complexSpatialProjection_apply, physicalSpatialProjection_apply,
    physicalOptionCoordinates, physical_euclideanCoordinates_apply]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_FullProjection
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact physical complex coordinates as a surjective real-linear map
from all three-slot spacetime coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology

def fullPhysicalProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (ℂ × (Option (Fin d) → ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj ((0 : Fin (d + 2)), (1 : Fin 3))) +
    Complex.I • Complex.ofRealCLM.comp
      (EuclideanSpace.proj ((0 : Fin (d + 2)), (2 : Fin 3)))).prod
  (ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (1 : Fin 3))) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (2 : Fin 3))))

theorem fullPhysicalProjection_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y) =
      (energyComplexTime z, physicalSpatialProjection d y) := by
  apply Prod.ext
  · change ((fiberEmbedding (d + 1) 3 z y (0, 1) : ℂ) +
        Complex.I * (fiberEmbedding (d + 1) 3 z y (0, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      energyComplexTime]
  · ext i
    change ((fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      physicalSpatialProjection_apply]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_BoundaryTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact boundary jets under extension of the rational physical defining function. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology Matrix.Norms.Elementwise

def physicalFullDefining (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (fullPhysicalProjection d x).1 (fullPhysicalProjection d x).2

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Frequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet

/-- The spatial frequency of a null-coordinate mode in the sector frame. -/
def packetSpatialFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm
    (fun i => Option.casesOn i (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2)
      (fun j => κ * v j))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

def packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (2 * Real.pi)⁻¹ • packetSpatialFrequency κ v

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
open OAI.Analysis.Calculus.Current

/-- The dimensionless positive null frequency in the manuscript. -/
def gaussianFrequencyK {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (η none + ‖η‖) / Real.sqrt 2

def transverseFrequency {d : ℕ} : OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj (some i)))

def gaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  (gaussianFrequencyK η)⁻¹ • transverseFrequency η

def gaussianPhaseMap {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  Real.sqrt (gaussianFrequencyK p.2 / (2 * Real.pi)) • (p.1 - gaussianVelocity p.2)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_AngularCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

def radialAngularCutoff {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (scale : ℝ) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ρ η * χ (scale • gaussianVelocity η)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_GaussianPrefactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

def gaussianB0 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (1 + inner ℝ (gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2

def gaussianB1 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (inner ℝ (Complex.I • gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2

def gaussianB {d : ℕ} (j : Fin 2) (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  if j = 0 then gaussianB0 p else gaussianB1 p

def gaussianForwardAmplitude {d : ℕ} (j : Fin 2)
    (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  (gaussianB j p * (gaussianFrequencyK p.2) ^ ((d : ℝ) / 2) : ℝ)

def gaussianInverseAmplitude {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ((gaussianB0 p)⁻¹ * (gaussianFrequencyK p.2) ^ (-(d : ℝ) / 2) : ℝ)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ForwardSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

def gaussianForwardCore {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianForwardAmplitude j (W, η) * Complex.exp
      (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))

def gaussianForwardSymbol {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) • gaussianForwardCore j ρ χ L W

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

open OAI.Analysis.Calculus.Current _root_.MeasureTheory Set
open scoped ComplexConjugate

attribute [local instance] OAI.Analysis.PDE.Concentration.instMeasureSpaceUnitAddCircle_solutions_1
local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_1_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_1_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def spatialFromCoordinates {d : ℕ} (x : Option (Fin d) → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm x

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Recovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff

noncomputable def smoothedSquare {d : ℕ} (h : ℝ) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Current
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

noncomputable def movingEmbedAddHom (e : ℂ) : ℂ →+ Quaternion ℝ where
  toFun := OAI.Analysis.Calculus.Current.movingEmbed e
  map_zero' := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi]
  map_add' c d := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi] <;> ring

noncomputable def currentTimeColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → Quaternion ℝ) : Quaternion ℝ :=
  (Real.sqrt 2)⁻¹ • (OAI.Analysis.Calculus.Current.currentColumn W v a none - OAI.Analysis.Calculus.Current.currentColumn W v a (some none))

noncomputable def currentModeScalar {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  (((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
    Real.exp (-κ * ‖z none‖ / 2 * OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v) : ℝ) : ℂ) *
    OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) x

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_InverseSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

def gaussianInverseCore {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianInverseAmplitude (W, η) * Complex.exp
      ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))

def gaussianInverseSymbol {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  (h ^ d * L ^ ((d : ℝ) / 2)) • gaussianInverseCore ρ χ L W

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_WaveBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current

def gaussianWaveOutput {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ) (h L : ℝ)
    (W : TransverseSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave ξ (fun i => gaussianForwardSymbol j ρ χ h L W ((2 * Real.pi * h) • ξ i) * a i)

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

open OAI.Analysis.Calculus.Current

def transverseRatio {d : ℕ} (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm (OAI.Analysis.Calculus.Current.ratio z)

def packetScalarCurrent {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  ∑ i, (currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun k => (v i k : ℂ)) : ℂ) *
    currentModeScalar (κ i) (cR i) (cI i) (v i) x z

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

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

def timeComponentCLM (d : ℕ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • OAI.Analysis.Calculus.Quaternion.currentQuadraticCLM (OAI.Analysis.Calculus.Current.timeVector d)

def packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  gaussianWaveOutput j ρ χ h L (transverseRatio z)
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_DensityBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff

def packetBaseWave {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialCellL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current _root_.MeasureTheory Set

def spatialUnitCell (d : ℕ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) := {x | ∀ i, x i ∈ Ioc 0 1}

def spatialCellMap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d := (100 : ℝ) • R.toContinuousLinearMap

def physicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  spatialCellMap R '' spatialUnitCell d

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

def spatialDefiningMatrix (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)

def spatialBackgroundMatrix (d : ℕ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialHessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix ComplexOrder

def spatialDefiningFunction (d : ℕ) (a : ℝ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d

def spatialBackgroundFunction (d : ℕ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2) ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d

end OAI.Analysis.PDE.Concentration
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

theorem LatticePeriodic.representative {W : Type*} {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : E → W} (hf : LatticePeriodic e b f) (x : E) :
    f (latticeRepresentative e b x) = f x := by
  simpa only [latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    using hf x (-ZSpan.floor b (e x).1)

theorem latticeRepresentative_mem_sublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} {r : E → ℝ} (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) {x : E} (hx : r x ≤ 0) :
    latticeRepresentative e b x ∈ latticeSublevelCell e b C r := by
  constructor
  · refine ⟨(ZSpan.fract b (e x).1, (e x).2), ⟨?_, hbounded x hx⟩, rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e x).1)
  · change r (latticeRepresentative e b x) ≤ 0
    rw [hr.representative]
    exact hx

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Fiber
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def physicalSpatialRealVector (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  WithLp.toLp 2 (fun i => y ((finSuccEquiv d).symm i, 0))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- Put the physical real spatial vector and complex transverse vector back
into the three-slot coordinates used by the Dirichlet problem. -/
def spatialPacketEmbedding (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 :=
  OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (fun i => y (finSuccEquiv d i)) q

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Output_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def physicalNullTime (d : ℕ) (t : ℝ) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => t / Real.sqrt 2
  | some none => -t / Real.sqrt 2
  | some (some _) => 0

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Scaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current

def packetSupNorm {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) : ℝ :=
  sSup (Set.range (fun y => ‖packetBaseWave κ cR cI v 0 y‖))

end OAI.Analysis.PDE.Concentration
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

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current

attribute [local instance] OAI.Analysis.PDE.Concentration.torusPacketCircleMeasureSpace
local instance torusPacketCircleHaar_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusPacketCircleProbability_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def torusPacket {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : C(UnitAddTorus (Option (Fin d)), ℂ) :=
  torusIndexedWave m (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FrequencyParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets

def realGaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) : ℝ :=
  η (some i) / gaussianFrequencyK η

def spatialFinIsometry (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv d).symm

/-- A standard torus frequency expressed in a rotated physical sector frame. -/
def orientedPeriodicFrequency {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Fin (d + 1) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  R ((spatialFinIsometry d).symm (OAI.Analysis.Fourier.WavePackets.periodicFrequency m))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped RealInnerProductSpace

def angularChartAxis {d : ℕ} (c : Fin d → ℝ) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases 1 c)

@[simp] theorem angularChartAxis_zero {d : ℕ} (c : Fin d → ℝ) :
    angularChartAxis c 0 = 1 := rfl

@[simp] theorem angularChartAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    angularChartAxis c i.succ = c i := by simp [angularChartAxis]

def angularChartRotation {d : ℕ} (c : Fin d → ℝ) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
  Submodule.reflection (ℝ ∙ (angularChartAxis c -
    ‖angularChartAxis c‖ • EuclideanSpace.single 0 1))ᗮ

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularCompact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform

/-- One fixed compact packet-frequency set will contain all the rotated
grid sectors, independently of the grid scale. -/
def angularPacketCompact (d : ℕ) (ε B : ℝ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  {η | ‖η‖ ≤ B ∧ ε ≤ η none ∧
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ OAI.Analysis.PDE.Concentration.gaussianFrequencyK η / 40}

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Cubes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

def translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - integerVector k ∈ coordinateCube n r}

noncomputable def cubeSpacetimeMeasure (n : ℕ) (k : Fin n → ℤ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.restrict (translatedCube n (1 / 2) k))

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

attribute [local instance] OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_4
local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_4_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_4_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def localizedData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (translatedCube n 5 k).indicator f

noncomputable def centeredData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (coordinateCube n 5).indicator (fun X => f (integerVector k + X))

noncomputable def nearWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ × EuclideanSpace ℝ (Fin n) → ℂ :=
  cubeAssembly fun k q => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EuclideanLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Green

def euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Set (EuclideanSpace ℝ ι) :=
  OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' (L '' Icc a b)

def latticeCoordinateField {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (F : ι → EuclideanSpace ℝ ι → ℝ)
    (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  F (c.symm i) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)

def CompatibleLatticeFaces {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) =
        r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i =
        linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i) ∨
    (0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i = 0 ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i = 0)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_FiberCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Only fibers reached by the time test need a cutoff-mass bound. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet

theorem weighted_normalCutoff_bound_of_active_fibers {n s : ℕ}
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hr : Continuous r)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hηc : Continuous η) (hηi : Integrable η)
    {M : ℝ}
    (hM : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, η z ≠ 0 → ∀ k : ℕ,
      (∫ y in (fiberEmbedding n s z) ⁻¹' S,
        normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (k : ℕ) :
    (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤
      M * ∫ z, ‖η z‖ := by
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr
  have hi : IntegrableOn (fun x => ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hηc.comp (timeProjection n s).continuous).norm.mul hw)
  have he := integral_set_time_weight hS (fun z => ‖η z‖) hi
  have hreorder : (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) =
      ∫ x in S, ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hreorder, he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _)
      (integral_nonneg (fun y => normalCutoffWeight_nonneg _ _)))) (hηi.norm.const_mul M) ?_
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : η z = 0
  · simp only [hz, norm_zero, zero_mul, mul_zero, le_refl]
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM z hz k) (norm_nonneg (η z))

theorem exists_uniform_physical_spatial_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ y in euclideanCoordinates c ⁻¹'
          Icc (physicalBoxLower (physicalOptionCoordinates c))
            (physicalBoxUpper (physicalOptionCoordinates c)),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (physicalSpatialProjection d y)) k) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_cutoff_bound d (physicalOptionCoordinates c)
  refine ⟨M, hM, ?_⟩
  intro a τ ha ht ht' k
  have heq := (measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
    (euclideanCoordinates c).toHomeomorph.measurableEmbedding
    (fun x => normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
      (complexSpatialProjection (physicalOptionCoordinates c) x)) k)
    (Icc (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c)))
  simp only [complexSpatialProjection_euclidean] at heq
  rw [heq]
  exact hbound a τ ha ht ht' k

end OAI.Analysis.PDE.Green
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

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology

theorem physical_extension_cutoff_weight {d : ℕ}
    (a : ℝ) (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hneg : ∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : energyComplexTime z ∈ T)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (k : ℕ) :
    normalCutoffWeight (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) k =
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z)
        (physicalSpatialProjection d y)) k := by
  rw [fullPhysicalProjection_fiber]
  exact normalCutoffWeight_eq_of_sublevel
    (fun h => (heq _ hz _ h.le).eq_of_nhds) (hneg _ hz _) k

/-- The uniform constant depends only on the spatial dimension and coordinate
ordering, not on the time window, scale, extension, or test. -/
theorem exists_uniform_physical_weighted_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ), 0 < a →
      ∀ (T : Set ℂ), (∀ τ ∈ T, a ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4) →
      ∀ (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ), Continuous R →
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) →
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) →
      ∀ (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)), MeasurableSet S → Bornology.IsBounded S →
      (∀ z, (fiberEmbedding (d + 1) 3 z) ⁻¹' S ⊆
        euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) →
      ∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ), Continuous η → Integrable η →
      (energyComplexTime '' tsupport η ⊆ T) → ∀ k : ℕ,
      (∫ x in S, normalCutoffWeight (R (fullPhysicalProjection d x)) k *
        ‖η (timeProjection (d + 1) 3 x)‖) ≤ M * ∫ z, ‖η z‖ := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_spatial_cutoff_bound c
  refine ⟨M, hM, ?_⟩
  intro a ha T hT R hR heq hneg S hS hSb hsubset η hη hηi hsupport k
  apply weighted_normalCutoff_bound_of_active_fibers hS hSb
    (hR.comp (fullPhysicalProjection d).continuous) hη hηi _ k
  intro z hz j
  have hzT : energyComplexTime z ∈ T :=
    hsupport (mem_image_of_mem energyComplexTime (subset_tsupport _ hz))
  let V := euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
    (physicalBoxUpper (physicalOptionCoordinates c))
  have hw : Continuous (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) :=
    (continuous_normalCutoffWeight j).comp
      (hR.comp ((fullPhysicalProjection d).continuous.comp
        ((continuous_fiberEmbedding (d + 1) 3).comp
          (continuous_const.prodMk continuous_id))))
  have hi : IntegrableOn (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (isBounded_euclidean_cell c _ _) hw
  calc
    _ ≤ ∫ y in V, normalCutoffWeight
        (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j := by
      apply setIntegral_mono_set hi
      · exact Filter.Eventually.of_forall (fun y => normalCutoffWeight_nonneg _ _)
      · exact Filter.Eventually.of_forall (hsubset z)
    _ = ∫ y in V, normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a
        (energyComplexTime z) (physicalSpatialProjection d y)) j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => physical_extension_cutoff_weight a R heq hneg hzT y j)
    _ ≤ M := hbound a _ ha (hT _ hzT).1 (hT _ hzT).2 j

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_EnergyCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def physicalLatticeEnergyCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalEnergyCell d a

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Input_Integrability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise

def closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  (fun q => spatialCellMap R (spatialFromCoordinates q)) '' Icc (0 : Option (Fin d) → ℝ) 1

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Measure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- The physical coordinate split with the same Euclidean spatial volume as
the packet Fourier estimates. -/
def physicalPacketSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    (OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ)) :=
  (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).trans
    (((spatialPiCoordinates d).symm.toHomeomorph.toMeasurableEquiv).prodCongr
      (MeasurableEquiv.refl _))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FluxPullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Green

def pulledLatticeFlux {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (p : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  linearPiola L (latticeCoordinateField c F) (OAI.Analysis.PDE.Green.euclideanCoordinates c x) (c p)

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

open OAI.Analysis.Calculus.Quaternion

theorem quaternionHessian_translation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace n s → ℝ) (a x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ f (a + y)) x = quaternionHessian e f (a + x) := by
  have heq : realHessian (fun y ↦ f (a + y)) x = realHessian f (a + x) := by
    apply Matrix.ext
    intro i j
    change fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x (coordinateVector i) (coordinateVector j) = _
    rw [second_fderiv_translation]
    rfl
  exact congrArg (OAI.Analysis.Calculus.Quaternion.hessianMap e) heq

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Comparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology Matrix ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem quaternionHessian_gap_posDef_of_barrier {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : CoordinateSpace n 4}
    (hrpos : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := OAI.LinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian F x) = -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x := by
    rw [← neg_one_smul ℝ (realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x + (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x +
        ε • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x := by
    dsimp only [F]
    rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots (hf.add (hg.const_smul (-1 : ℝ))) hr,
      quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg]
  have hgap : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x =
      -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x + ε • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x := by
    rw [hHF]
    module
  rw [hgap, OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)

end OAI.Analysis.PDE.Dirichlet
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

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem quaternionHessian_congr_germ {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hfg : f =ᶠ[𝓝 x] g) : quaternionHessian e f x = quaternionHessian e g x := by
  have hD := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change OAI.Analysis.Calculus.Quaternion.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ f) x (coordinateVector i) (coordinateVector j)) =
    OAI.Analysis.Calculus.Quaternion.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) x (coordinateVector i) (coordinateVector j))
  rw [hD]

/-- The nonlinear maximum argument needs C² regularity only near the
interior maximizing point, not an extension through the physical boundary. -/
theorem quaternionHessian_gap_posDef_of_barrier_at {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  obtain ⟨r', hr', hreq⟩ := exists_contDiff_extension_near_point hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx : (f' x + (-1 : ℝ) • g' x) + ε • r' x =
        (f x + (-1 : ℝ) • g x) + ε • r x := heq.self_of_nhds
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r' x)).PosDef := by
    rwa [quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hreq]
  have hh := quaternionHessian_gap_posDef_of_barrier hf' hg' hr' hε hR hm
  simpa only [quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hgeq,
    quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hfeq] using hh

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeFaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
  OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

def physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
    (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0))))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Propagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weak propagation on the source's actual moving fibers. All artificial
boxes, cutoff masses, defining-function extensions, and face cancellations
are constructed here. The remaining inputs are the actual current/PDE and
boundary conditions, not an assumed energy or Laplacian estimate. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

def physicalCutoffConstant {d k : ℕ} (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : ℝ :=
  Classical.choose (exists_uniform_physical_weighted_cutoff_bound c)

def physicalPropagationDomain (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {x | (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) ∧
    physicalFullDefining d a x < 0}

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_QuaternionPadding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology

/-- Padding by an unused periodic fourth slot preserves the actual
quaternionic Hessian, with no dimensional normalization factor. -/
theorem quaternionHessian_dropFourth {m : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => f (dropFourth m y)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f (dropFourth m x) := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    OAI.Analysis.PDE.Green.second_fderiv_comp_linear (dropFourth m) hf]
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_smul, add_zero,
    dropFourth_coordinate_castSucc, fourSlots_castSucc]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_PeriodBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module Function OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem latticePeriodic_of_basis_periods {E P V W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hp : ∀ i, Periodic f (e.symm (b i, 0))) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f := by
  have hall : ∀ p ∈ Submodule.span ℤ (range b), Periodic f (e.symm (p, 0)) := by
    intro p hp'
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hp i
    | zero =>
      intro x
      change f (x + e.symm 0) = f x
      rw [map_zero, add_zero]
    | add x y hx hy hpx hpy =>
      have he : e.symm (x + y, 0) = e.symm (x, 0) + e.symm (y, 0) := by
        rw [← map_add]
        simp
      rw [he]
      exact hpx.add_period hpy
    | smul a x hx hpx =>
      have he : e.symm (a • x, 0) = a • e.symm (x, 0) := by
        rw [← map_zsmul]
        simp
      rw [he]
      exact hpx.zsmul a
  intro x l
  have he : e.symm ((e x).1 + (l : P), (e x).2) = x + e.symm ((l : P), 0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  rw [he]
  exact hall l l.property x

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddingLattice
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem paddedLatticeSplit_symm (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (p : P) (d : Fin m → ℝ) (v : V) :
    (paddedLatticeSplit e).symm ((p,d),v) =
      insertFourth m (e.symm (p,v)) + fourthInjection m d := rfl

omit [Fintype ι] in
theorem latticePeriodic_dropFourth {W : Type*} (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (b : Basis ι ℝ P) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
      (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 => f (dropFourth m x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  rcases i with i | i
  · have hper := hf (dropFourth m x) ⟨b i, Submodule.subset_span (mem_range_self i)⟩
    have he : e.symm ((e (dropFourth m x)).1 + b i, (e (dropFourth m x)).2) =
        dropFourth m x + e.symm (b i, 0) := by
      apply e.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_add]
      apply Prod.ext <;> simp
    rw [he] at hper
    simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_insertFourth,
      dropFourth_fourthInjection, add_zero] using hper
  · simp only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_fourthInjection, add_zero, Prod.mk_zero_zero, map_zero]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ContinuousComparison
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- Nonlinear comparison on a periodic domain. A compact representative set
replaces compactness of the full lifted sublevel set. Only `r = 0` receives
boundary data; periodic cell faces do not. -/
theorem quaternionic_dirichlet_comparison_continuous_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := quaternionHessian_gap_posDef_of_barrier_at
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.LinearAlgebra.Moore.complexify, OAI.LinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.LinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle

section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem quaternionic_dirichlet_comparison_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_continuous_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr hfc hgc
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd

theorem quaternionic_dirichlet_uniqueness_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hf hg hr hfc hgc hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hg hf hr hgc hfc hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx

end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_DummyIndependence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder

theorem latticePeriodic_translate {E P V W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (c : E) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (c + x)) := by
  intro x l
  have he : c + e.symm ((e x).1 + (l : P), (e x).2) =
      e.symm ((e (c + x)).1 + (l : P), (e (c + x)).2) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    apply Prod.ext <;> simp [add_assoc]
  simpa only [he] using hf (c + x) l

/-- Uniqueness forces a periodic Dirichlet solution to inherit any
translation symmetry of its domain, background, and density. -/
theorem dirichlet_translation_invariance {m : ℕ} (hm : 1 ≤ m)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r B F u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B)
    (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hupos : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x) = F x)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (c : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)
    (hrc : ∀ x, r (c + x) = r x) (hBc : ∀ x, B (c + x) = B x)
    (hFc : ∀ x, F (c + x) = F x) :
    ∀ x, r x ≤ 0 → u (c + x) = u x := by
  let v := fun x => B x + u x
  have hv : ContDiff ℝ 2 v := hB.add hu
  have hvc : ContDiff ℝ 2 (fun x => v (c + x)) := hv.comp (contDiff_const.add contDiff_id)
  have hpv : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b v := hBper.add huper
  have hpositive : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x)).PosDef := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation]
    exact hupos _ (by simpa only [hrc] using hx)
  have hdet : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x) =
        OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation, heq _ (by simpa only [hrc] using hx), heq _ hx, hFc]
  have hbd : ∀ x, r x = 0 → v (c + x) = v x := by
    intro x hx
    simp only [v, hBc, hzero x hx, hzero (c + x) (by simpa only [hrc] using hx)]
  have huniq := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice hm e b hC
    hvc.contDiffOn hv.contDiffOn hr hvc.continuous.continuousOn hv.continuous.continuousOn
    hbounded hrper (latticePeriodic_translate e b hpv c) hpv hrpos hpositive hupos hdet hbd
  intro x hx
  have he := huniq x hx
  simpa only [v, hBc, add_right_inj] using he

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

theorem isClosed_holderGraph (α : ℝ) :
    IsClosed (holderGraph X F α : Set ((X →ᵇ F) × (DistinctPairs X →ᵇ F))) := by
  change IsClosed {p : (X →ᵇ F) × (DistinctPairs X →ᵇ F) | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    (((boundedEvaluation q).continuous.comp continuous_snd).const_smul _)
    (((boundedEvaluation q.val.1).continuous.comp continuous_fst).sub
      ((boundedEvaluation q.val.2).continuous.comp continuous_fst))

instance instCompleteSpaceHolderMap {α : ℝ} [CompleteSpace F] : CompleteSpace (HolderMap X F α) :=
  (isClosed_holderGraph (X := X) (F := F) α).isComplete.completeSpace_coe

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CompactLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem uniform_limit_zeroExtend {E Y : Type*} [UniformSpace Y] [Zero Y]
    {K : Set E} {u : ℕ → E → Y} {v : K → Y}
    (h : TendstoUniformly (fun k (x : K) ↦ u k x) v atTop) :
    TendstoUniformlyOn u (zeroExtend v) atTop K := by
  intro U hU
  filter_upwards [h U hU] with k hk
  intro x hx
  simpa only [zeroExtend_apply v hx] using hk ⟨x, hx⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_DerivativeBanach
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isClosed_derivativeGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) :
    IsClosed (derivativeGraph (F := F) hΩK : Set ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)))) := by
  let : MetricSpace (K →ᵇ F) := BoundedContinuousFunction.instMetricSpace
  let : MetricSpace (K →ᵇ (E →L[ℝ] F)) := BoundedContinuousFunction.instMetricSpace
  apply IsSeqClosed.isClosed
  intro p q hp hq
  have hf : TendstoUniformly (fun k x ↦ (p k).1 x) q.1 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto q).comp hq)
  have hD : TendstoUniformly (fun k x ↦ (p k).2 x) q.2 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto q).comp hq)
  have hf' : TendstoUniformly (fun k (x : K) ↦ boundedZeroExtension (p k).1 x)
      (fun x ↦ q.1 x) atTop := by
    have heq : (fun k (x : K) ↦ boundedZeroExtension (p k).1 x) =
        fun k (x : K) ↦ (p k).1 x := by
      funext k x
      exact boundedZeroExtension_apply _ x.property
    rw [heq]
    exact hf
  have hD' : TendstoUniformly (fun k (x : K) ↦ boundedZeroExtension (p k).2 x)
      (fun x ↦ q.2 x) atTop := by
    have heq : (fun k (x : K) ↦ boundedZeroExtension (p k).2 x) =
        fun k (x : K) ↦ (p k).2 x := by
      funext k x
      exact boundedZeroExtension_apply _ x.property
    rw [heq]
    exact hD
  have hflim : TendstoUniformlyOn (fun k ↦ boundedZeroExtension (p k).1)
      (boundedZeroExtension q.1) atTop Ω := (OAI.Analysis.PDE.Dirichlet.uniform_limit_zeroExtend hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ boundedZeroExtension (p k).2)
      (boundedZeroExtension q.2) atTop Ω :=
    ((OAI.Analysis.PDE.Dirichlet.uniform_limit_zeroExtend hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [boundedZeroExtension_apply _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [boundedZeroExtension_apply _ (hΩK hx)] at hh

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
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

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
instance instC2HolderNormedAddCommGroup {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance

instance instC2HolderNormedSpace {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance

theorem isClosed_secondJetGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) :
    IsClosed (secondJetGraph (F := F) hΩK α : Set (SecondJetAmbient (F := F) K α)) := by
  exact ((isClosed_derivativeGraph (F := F) hΩ hΩK).preimage
    (valueGradientMap K α).continuous).inter
    ((isClosed_derivativeGraph (F := E →L[ℝ] F) hΩ hΩK).preimage
      (gradientHessianMap K α).continuous)

instance instCompleteSpaceC2HolderOfFactIsOpen {Ω K : Set E} [Fact (IsOpen Ω)] (hΩK : Ω ⊆ K) (α : ℝ) [CompleteSpace F] :
    CompleteSpace (C2Holder (F := F) hΩK α) := by
  let : CompleteSpace (E →L[ℝ] F) := inferInstance
  let : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : CompleteSpace (K →ᵇ F) := inferInstance
  let : CompleteSpace (K →ᵇ (E →L[ℝ] F)) := inferInstance
  let : CompleteSpace (HolderMap K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace ((K →ᵇ (E →L[ℝ] F)) ×
      HolderMap K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace (SecondJetAmbient (F := F) K α) := inferInstance
  exact (isClosed_secondJetGraph (F := F) Fact.out hΩK α).isComplete.completeSpace_coe

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
theorem hasFDerivAt_value (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f)) (C2Holder.firstDerivative f ⟨x, hΩK hx⟩) x :=
  f.property.1 x hx

theorem hasFDerivAt_firstDerivative (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (C2Holder.secondDerivative f ⟨x, hΩK hx⟩) x := f.property.2 x hx

theorem norm_value_le (f : C2Holder (F := F) hΩK α) : ‖C2Holder.value f‖ ≤ ‖f‖ := le_max_left _ _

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

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousOn_boundedZeroExtension {K : Set E} (f : K →ᵇ F) :
    ContinuousOn (boundedZeroExtension f) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun x : K ↦ boundedZeroExtension f x) = fun x ↦ f x := by
    funext x
    exact boundedZeroExtension_apply f x.property
  change Continuous (fun x : K ↦ boundedZeroExtension f x)
  rw [heq]
  exact f.continuous

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

theorem hasFDerivAt_value_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f))
      (boundedZeroExtension (C2Holder.firstDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_value f hx

theorem hasFDerivAt_first_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_firstDerivative f hx

theorem genuine_derivatives (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α)
    {x : E} (hx : x ∈ Ω) :
    fderiv ℝ (boundedZeroExtension (C2Holder.value f)) x = C2Holder.firstDerivative f ⟨x, hΩK hx⟩ ∧
    fderiv ℝ (fderiv ℝ (boundedZeroExtension (C2Holder.value f))) x =
      C2Holder.secondDerivative f ⟨x, hΩK hx⟩ := by
  refine ⟨(C2Holder.hasFDerivAt_value f hx).fderiv, ?_⟩
  have heq : fderiv ℝ (boundedZeroExtension (C2Holder.value f)) =ᶠ[𝓝 x]
      boundedZeroExtension (C2Holder.firstDerivative f) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (C2Holder.hasFDerivAt_value_extension f hy).fderiv
  exact heq.fderiv_eq.trans (C2Holder.hasFDerivAt_firstDerivative f hx).fderiv

end C2Holder
end OAI.Analysis.Normed.Function.Holder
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

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletFirstDerivativeNormedSpace
local instance dirichletSecondDerivativeNormedGroup_r8beb04_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletSecondDerivativeNormedSpace
def firstDerivativeCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ (E →L[ℝ] F)) where
  toFun := C2Holder.firstDerivative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.comp continuous_subtype_val

def secondDerivativeCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) where
  toFun := C2Holder.secondDerivative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp
    (continuous_snd.snd.comp continuous_subtype_val)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Calculus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

noncomputable def cylinderAxis (i : Fin 3) : CylinderSpace :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

noncomputable def cylinderRadial (θ : ℝ) : CylinderSpace :=
  Real.cos θ • cylinderAxis 1 + Real.sin θ • cylinderAxis 2

noncomputable def cylinderAngular (θ : ℝ) : CylinderSpace :=
  -Real.sin θ • cylinderAxis 1 + Real.cos θ • cylinderAxis 2

noncomputable def cylinderPoint (t r θ : ℝ) : CylinderSpace :=
  t • cylinderAxis 0 + r • cylinderRadial θ

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_AngularAverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

noncomputable def cylinderAngularAverage (f : CylinderSpace → ℝ) (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (cylinderPoint t r θ)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set

noncomputable def cylinderCartesianEquiv : CylinderSpace ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))

noncomputable def cylinderComplexEquiv : CylinderSpace ≃ᵐ ℝ × ℂ :=
  cylinderCartesianEquiv.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivRealProd.symm)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Volume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set

noncomputable def cylinderShell (t₀ t₁ a b : ℝ) : Set CylinderSpace :=
  cylinderComplexEquiv ⁻¹' (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_OuterRegion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

noncomputable def outerAnnulus : Set CylinderSpace :=
  {x | 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Separable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

noncomputable def cylinderAxisComplement : Set CylinderSpace :=
  {x | (cylinderComplexEquiv x).2 ≠ 0}

noncomputable def cylinderSeparable (w S : ℝ → ℝ) (x : CylinderSpace) : ℝ :=
  w (x 0) * S ‖(cylinderComplexEquiv x).2‖

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EscapeFunction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

noncomputable def cylinderEscapeFunction (ρ : ℝ) : CylinderSpace → ℝ :=
  cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Average
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

noncomputable def cylinderAverage (f : CylinderSpace → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
    cylinderTimeWeight t * cylinderAngularAverage f t r

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Lower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

noncomputable def cylinderAnnulus (a : ℝ) : Set CylinderSpace :=
  {x | a < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FullSplit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

def timeSpaceSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ]
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s where
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.add_apply, Prod.snd_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · simp only [Prod.smul_fst, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.smul_apply, Prod.smul_snd]
    continuous_toFun := by
      change Continuous (fun x => OAI.Analysis.PDE.Green.timeSpaceEquiv n s x)
      apply Continuous.prodMk
      · change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1)
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst] using (OAI.Analysis.PDE.Green.timeProjection n s).continuous
      · apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin s => ℝ)).comp
        apply continuous_pi
        intro ⟨i, α⟩
        change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α))
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply] using
          (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) × Fin s => ℝ) (i.succ, α))
    continuous_invFun := by
      change Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
        (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm (p.1, p.2))
      simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply] using OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s

/-- Real periodic coordinates are separated from time and complex transverse
coordinates without changing the physical spatial lattice. -/
def fullPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
    (Fin (d + 1) → ℝ) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  (timeSpaceSplit (d + 1) 3).trans
    (((ContinuousLinearEquiv.refl ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)).prodCongr (physicalSpatialSplit d)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)
      (Option (Fin d) → ℂ)).symm.trans
    (((ContinuousLinearEquiv.prodComm ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Option (Fin d) → ℂ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin (d + 1) → ℝ) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
      (Option (Fin d) → ℂ)))))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalRegularity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

/-- Joint smoothness on a neighborhood of the closed spatial fibers at
admissible times. No regularity is required at the degenerate inner time
boundary, the outer time boundary, or away from the closed fibers. -/
def PacketLocalSmooth (d : ℕ) (a : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) : Prop :=
  ∃ U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3), IsOpen U ∧ ContDiffOn ℝ ∞ u U ∧
    ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 → x ∈ U

def packetCompactTransverse (d : ℕ) (a : ℝ) (T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_EnergyCylinder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

def packetEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (lam : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :=
  OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
    (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u

def packetPropagationError {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ε G : ℝ) : ℝ :=
  |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
    ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Solution
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

/-- The concrete Dirichlet data needed by the concentration argument. This
record contains an actual smooth solution and its physical PDE, not an energy
or smoothing estimate. Existence of this record is a separate theorem. -/
structure PhysicalPacketSolution {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ
  smooth : PacketLocalSmooth (n + 1) a u
  periodic : ∀ (j : Fin (n + 2)) x,
    u (x + physicalCellPeriod (packetFullCoordinates n) R j) = u x
  nonpositive : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0
  boundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
    ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0
  admissible : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef
  equation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Dirichlet_Padding
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

/-- The extra periodic coordinates preserve every fixed-data hypothesis
of the general Dirichlet theorem. -/
def PeriodicQuaternionicData.padFourth (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    PeriodicQuaternionicData (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      OAI.Analysis.Calculus.Quaternion.fourSlots (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) where
  dimension := D.dimension
  defining x := D.defining (dropFourth m x)
  background x := D.background (dropFourth m x)
  density x := D.density (dropFourth m x)
  transverse := D.transverse
  compact := D.compact
  bounded x hx := D.bounded _ hx
  defining_smooth := D.defining_smooth.comp (dropFourth m).contDiff
  background_smooth := D.background_smooth.comp (dropFourth m).contDiff
  density_smooth := D.density_smooth.comp (dropFourth m).contDiff
  defining_periodic := latticePeriodic_dropFourth e b D.defining_periodic
  background_periodic := latticePeriodic_dropFourth e b D.background_periodic
  density_periodic := latticePeriodic_dropFourth e b D.density_periodic
  regular x hx hzero := by
    apply D.regular _ hx
    ext v
    have hz := congrArg (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] ℝ => L (insertFourth m v)) hzero
    have hd := fderiv_comp x (D.defining_smooth.differentiable (by simp) _)
      (dropFourth m).differentiableAt
    change fderiv ℝ (fun y => D.defining (dropFourth m y)) x = _ at hd
    rw [hd] at hz
    simpa only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      dropFourth_insertFourth, zero_apply] using hz
  defining_positive x hx := by
    rw [quaternionHessian_dropFourth (D.defining_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    exact D.defining_positive _ hx
  background_nonnegative x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    exact D.background_nonnegative _ hx
  background_degenerate x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    exact D.background_degenerate _ hx
  density_positive x hx := D.density_positive _ hx

theorem PeriodicQuaternionicSolution.dummy_translation
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (d : Fin m → ℝ) : ∀ x, D.defining (dropFourth m x) ≤ 0 →
      S.u (fourthInjection m d + x) = S.u x := by
  apply dirichlet_translation_invariance (m := m) (P := P × (Fin m → ℝ))
    (V := V) (ι := ι ⊕ Fin m) D.dimension
    (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) D.compact
    (D.padFourth.defining_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (D.padFourth.background_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (S.smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    D.padFourth.bounded D.padFourth.defining_periodic D.padFourth.background_periodic S.periodic
    (fun x hx => D.padFourth.defining_positive x hx.le) S.admissible S.equation S.boundary
  all_goals intro x; simp only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, map_add,
    dropFourth_fourthInjection, zero_add]

theorem PeriodicQuaternionicSolution.independent_fourth
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hx : D.defining (dropFourth m x) ≤ 0) :
    S.u x = S.u (insertFourth m (dropFourth m x)) := by
  have he := S.dummy_translation D (fourthCoordinates m x) (insertFourth m (dropFourth m x))
    (by simpa only [dropFourth_insertFourth] using hx)
  rw [add_comm, insertFourth_dropFourth_add] at he
  exact he

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Dirichlet_Descent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder

variable {m : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

theorem latticePeriodic_basis_add {E P V ι W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (i : ι) (x : E) : f (x + e.symm (b i,0)) = f x := by
  have h := hf x ⟨b i, Submodule.subset_span (mem_range_self i)⟩
  have he : e.symm ((e x).1 + b i, (e x).2) = x + e.symm (b i,0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  simpa only [he] using h

theorem latticePeriodic_insertFourth {W : Type} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b) f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun y => f (insertFourth m y)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i y
  have h := latticePeriodic_basis_add (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
    (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
    hf (Sum.inl i) (insertFourth m y)
  simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, paddedLatticeSplit_symm, map_zero, add_zero, ← map_add] using h

theorem PeriodicQuaternionicSolution.descended_potential_hessian
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (hy : D.defining y < 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun z => D.background z + S.u (insertFourth m z)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun x => D.padFourth.background x + S.u x) (insertFourth m y) := by
  have hf : ContDiff ℝ 2 (fun z => D.background z + S.u (insertFourth m z)) :=
    (D.background_smooth.add (S.smooth.comp (insertFourth m).contDiff)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he := quaternionHessian_dropFourth hf (insertFourth m y)
  have hmem : {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 | D.defining (dropFourth m x) < 0} ∈ 𝓝 (insertFourth m y) :=
    (isOpen_lt (D.defining_smooth.continuous.comp (dropFourth m).continuous) continuous_const).mem_nhds
      (by change D.defining (dropFourth m (insertFourth m y)) < 0
          simpa only [dropFourth_insertFourth] using hy)
  have hg : (fun x => D.background (dropFourth m x) + S.u (insertFourth m (dropFourth m x))) =ᶠ[𝓝 (insertFourth m y)]
      (fun x => D.padFourth.background x + S.u x) := by
    filter_upwards [hmem] with x hx
    exact congrArg (fun t => D.background (dropFourth m x) + t)
      (S.independent_fourth D x hx.le).symm
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hg, dropFourth_insertFourth] at he
  exact he.symm

/-- A genuine four-slot solution descends to a genuine three-slot solution;
independence of the extra coordinates is proved by comparison. -/
def PeriodicQuaternionicSolution.descend
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth) :
    PeriodicQuaternionicSolution D where
  u y := S.u (insertFourth m y)
  smooth := S.smooth.comp (insertFourth m).contDiff
  periodic := latticePeriodic_insertFourth S.periodic
  boundary y hy := S.boundary _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  admissible y hy := by
    rw [S.descended_potential_hessian D y hy]
    exact S.admissible _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  equation y hy := by
    rw [S.descended_potential_hessian D y hy]
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using
      S.equation (insertFourth m y) (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)

end OAI.Analysis.Fourier.WavePackets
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

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green

def physicalOutputPatch {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' outputParameterPatch d γ

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Lipschitz
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

def normalizedPhysicalFiber (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  (fun p : ℂ × (Option (Fin d) → ℂ) => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 p.1 p.2)) ''
    OAI.Analysis.Calculus.Current.normalizedInverseParameters d

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PhysicalTrivialization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

theorem physicalFiberCoordinates_mem_parameter_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    {q : Option (Fin d) → ℂ} (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d := by
  have he := OAI.Analysis.PDE.Green.physical_defining_coordinates a τ q
  change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) ≤ (1 / 100 : ℝ)
  linarith

theorem physicalFiberTransport_defining {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (physicalFiberTransport a τ₀ τ q) =
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  exact (OAI.Analysis.Calculus.Current.physical_inverse_defining a τ _ ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).trans
    (OAI.Analysis.PDE.Green.physical_defining_coordinates a τ₀ q).symm

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddedTrivialization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

theorem paddedPhysicalTransport_split (d : ℕ) (a : ℝ) (τ₀ τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ τ x) =
      ((paddedPhysicalSplit d x).1, physicalFiberTransport a τ₀ τ (paddedPhysicalSplit d x).2) :=
  (paddedPhysicalSplit d).apply_symm_apply _

theorem paddedPhysicalTransport_defining (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) =
      paddedPhysicalDefining d a τ₀ x := by
  simpa only [paddedPhysicalDefining, paddedPhysicalTransport_split] using
    physicalFiberTransport_defining a τ₀ τ ha ht hx

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_TransportRegular
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

def transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    Set (ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀ ∧
    (paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ p.1 p.2)).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain p.1}

end OAI.Analysis.Fourier.WavePackets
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

omit [Fintype ι] [NormedSpace ℝ F] in
/-- Periodicity of a continuous boundary field follows from periodicity in
the dense interior. No boundary differentiability is required. -/
theorem latticePeriodic_boundary_field
    (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    {f : E → F} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (g : K →ᵇ F)
    (heq : EqOn (boundedZeroExtension g) f Ω) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension g) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have hKmap : MapsTo (fun y : E ↦ t + y) K K := by
    intro y hy
    have h := hKper y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
    exact h.mpr hy
  have hΩmap : MapsTo (fun y : E ↦ t + y) Ω Ω := by
    intro y hy
    have h := hΩper y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
    exact h.mpr hy
  have hi : EqOn (fun y : E ↦ boundedZeroExtension g (t + y))
      (boundedZeroExtension g) Ω := by
    intro y hy
    calc
      boundedZeroExtension g (t + y) = f (t + y) := heq (hΩmap hy)
      _ = f y := by simpa only [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] using hf y l
      _ = boundedZeroExtension g y := (heq hy).symm
  have hc : ContinuousOn (fun y : E ↦ boundedZeroExtension g (t + y)) K :=
    (continuousOn_boundedZeroExtension g).comp
      (continuous_const.add continuous_id).continuousOn hKmap
  have hk := hi.of_subset_closure hc (continuousOn_boundedZeroExtension g) hΩK hKΩ
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
  by_cases hx : x ∈ K
  · exact hk hx
  · have htx : t + x ∉ K := by
      have h := hKper x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
      exact fun ht ↦ hx (h.mp ht)
    change boundedZeroExtension g (t + x) = boundedZeroExtension g x
    simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx, htx]

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderQuaternion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

/-- The manuscript's quaternionic Hessian as a bounded map of Hölder spaces. -/
def quaternionHessianField {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q) :
    OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap K (Matrix (Fin m) (Fin m) Q) α :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (secondJetToQuaternionCLM e)).comp OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_PhysicalPushback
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
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

def physicalPushback (B₀ : E → ℝ) (Ψ : E → E)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : E) : ℝ :=
  B₀ x + OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val) (Ψ x)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_CalculusPacketPushbackGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Current

theorem paddedPhysicalTransport_into_domain (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining d a τ₀ x < 0)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hy : paddedPhysicalDefining d a τ y < 0) :
    r (paddedPhysicalTransport d a τ τ₀ y) < 0 := by
  apply (hrd _).mpr
  rw [paddedPhysicalTransport_defining d a τ τ₀ ha ht₀ hy.le]
  exact hy

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Interpolation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

namespace HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}

theorem norm_lowerHalf_le (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ max ‖HolderMap.value f‖ (Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖)) :=
  HolderMap.norm_ofBounded_le (by positivity) _ (Real.sqrt_nonneg _) (HolderMap.value_half_holder f)

theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ 2 * ‖f‖ := by
  apply (HolderMap.norm_lowerHalf_le hα f).trans
  apply max_le
  · linarith [HolderMap.value_norm_le f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [HolderMap.value_norm_le f, norm_nonneg f]

def lowerHalfLinear (hα : 0 ≤ α) : HolderMap X F α →ₗ[ℝ] HolderMap X F (α / 2) where
  toFun := HolderMap.lowerHalf hα
  map_add' _ _ := HolderMap.value_injective rfl
  map_smul' _ _ := HolderMap.value_injective rfl

def lowerHalfCLM (hα : 0 ≤ α) : HolderMap X F α →L[ℝ] HolderMap X F (α / 2) :=
  (HolderMap.lowerHalfLinear hα).mkContinuous 2 (HolderMap.norm_lowerHalf_le_twice hα)

end HolderMap
end OAI.Analysis.Normed.Function.Holder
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

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.extFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.extFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.extSecondDerivativeNormedGroup
local instance extSecondDerivativeNormedSpace_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
/-- If the interior is dense in the underlying closed domain, the jet is
uniquely determined by the function. There are no independent boundary jets. -/
theorem value_injective (hKΩ : K ⊆ closure Ω) :
    Function.Injective (C2Holder.value (F := F) (hΩK := hΩK) (α := α)) := by
  intro f g hfg
  have hG : EqOn (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (C2Holder.firstDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_value_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_value_extension g hx).fderiv, hfg]
  have hGK := hG.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative f))
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative g)) hΩK hKΩ
  have hGval : C2Holder.firstDerivative f = C2Holder.firstDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hGK x.property
  have hH : EqOn (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_first_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_first_extension g hx).fderiv, hGval]
  have hHK := hH.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) hΩK hKΩ
  have hHval : C2Holder.secondDerivative f = C2Holder.secondDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hHK x.property
  apply Subtype.ext
  apply Prod.ext hfg
  apply Prod.ext hGval
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective hHval

end OAI.Analysis.Normed.Function.Holder.C2Holder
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

abbrev FullSpaceC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :=
  C2Holder (F := ℝ) (show (univ : Set E) ⊆ univ from Subset.rfl) α

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

def fullValue (u : FullSpaceC2 E α) (x : E) : ℝ := OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩

theorem fullValue_norm_le (u : FullSpaceC2 E α) (x : E) : ‖fullValue u x‖ ≤ ‖u‖ :=
  ((OAI.Analysis.Normed.Function.Holder.C2Holder.value u).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le u)

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_BanachData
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

abbrev GlobalC2Holder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α

instance instGlobalC2HolderNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_WeakFourier
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

def fourierKernel {d : ℕ} (ξ x : Space d) : ℂ :=
  Real.fourierChar (-(inner ℝ x ξ))

@[simp] theorem norm_fourierKernel {d : ℕ} (ξ x : Space d) :
    ‖fourierKernel ξ x‖ = 1 := by
  unfold fourierKernel
  exact Circle.norm_coe _

def realFourier {d : ℕ} (f : Space d → ℝ) : Space d → ℂ :=
  𝓕 (fun x ↦ (f x : ℂ))

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d : ℕ}

def reflectionFamilyWeight (N : ℕ) (k : Fin d) (α : List (Fin d)) (j : Fin N) : ℝ :=
  reflectionCoefficient N j * reflectionNode j ^ α.count k

def reflectedDerivativeFamily (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d)) : (Fin d → ℝ) → ℝ :=
  reflectionExtension k reflectionNode (reflectionFamilyWeight N k α) (U α)

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_JetTransform
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual lower jets and their Hölder norms under affine normalization. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineGradientHolder {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)

@[simp] theorem affineGradientHolder_value {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) (x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineGradientHolder hα V x₀ L) x =
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value V (x₀ + L x)).comp L := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Coefficient
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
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

def normalizedHolderCoefficient {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixCongruenceCLM Q) (holderLinearAffinePullback hα A x₀ L)

@[simp] theorem normalizedHolderCoefficient_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L Q) x =
      Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀+L x) * Q.transpose := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_AffineDrift
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

/-- Transport a drift vector by an affine change of variables, together
with the scalar used to normalize the equation. -/
def affineDriftHolder (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap E E α :=
  c • OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)

@[simp] theorem affineDriftHolder_value (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x =
      c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffOperators
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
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

def cutoffFirstHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ χ x v)
    (((hχ.fderiv_right (m := 2) (by norm_num)).of_le (by norm_num)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ v) hα hα1

@[simp] theorem cutoffFirstHolder_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffFirstHolder hα hα1 χ hχ hχc v) x = fderiv ℝ χ x v := rfl

def cutoffSecondHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ (fderiv ℝ χ) x v w)
    ((((hχ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const)
    (by
      simpa only [Function.comp_def] using
        (((hχc.fderiv ℝ).fderiv_apply ℝ v).comp_left
          (g := fun l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => l w) rfl)) hα hα1

@[simp] theorem cutoffSecondHolder_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffSecondHolder hα hα1 χ hχ hχc v w) x = fderiv ℝ (fderiv ℝ χ) x v w := rfl

def holderMultiply {E : Type*} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ) a

@[simp] theorem holderMultiply_value {E : Type*} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderMultiply hα a b) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value a x * OAI.Analysis.Normed.Function.Holder.HolderMap.value b x := rfl

def matrixEntryHolder {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j) A

@[simp] theorem matrixEntryHolder_value {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixEntryHolder A i j) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j := rfl

def holderGradientEvaluation {m : ℕ} {α : ℝ} (v : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.apply ℝ ℝ v)

@[simp] theorem holderGradientEvaluation_value {m : ℕ} {α : ℝ}
    (v x : EuclideanSpace ℝ (Fin m))
    (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderGradientEvaluation v U) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value U x v := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRegularization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem norm_regularizedTrace_le {m : ℕ} {α : ℝ}
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x| ≤ ‖h‖ := by
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y)‖ ≤ (boundaryMollifier m).normed volume y * ‖h‖ := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le h _)
      ((boundaryMollifier m).nonneg_normed y)
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const ‖h‖
  simpa only [regularizedTrace, Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb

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

def compactBoundaryLift (e : E) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) : ℝ :=
  radialCutoff R x * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftEvaluation
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem regularizedTrace_holder_add (h g : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (t : ℝ) (z : E) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (h + g)) t z =
      regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z + regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y) + OAI.Analysis.Normed.Function.Holder.HolderMap.value g (z - t • y))) = _
  simp only [mul_add]
  exact integral_add (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous t z)
    (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous t z)

theorem regularizedTrace_holder_smul (c : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (t : ℝ) (z : E) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (c • h)) t z =
      c * regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (c * OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y))) = _
  simp only [mul_left_comm _ c]
  exact integral_const_mul c _

def regularizedTraceEvaluation (t : ℝ) (z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun h ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z
    map_add' := fun h g ↦ regularizedTrace_holder_add h g t z
    map_smul' := fun c h ↦ regularizedTrace_holder_smul c h t z
  } 1 (fun h ↦ by
    change ‖regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z‖ ≤ 1 * ‖h‖
    simpa only [one_mul, Real.norm_eq_abs] using norm_regularizedTrace_le h t z)

@[simp] theorem regularizedTraceEvaluation_apply (t : ℝ) (z : E) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    regularizedTraceEvaluation t z h = regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := rfl

def compactBoundaryLiftEvaluation (e : E) (R : ℝ) (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →L[ℝ] ℝ :=
  (radialCutoff R x * (inner ℝ e x) ^ 2 / 2) •
    regularizedTraceEvaluation (inner ℝ e x) (normalProjection e x)

@[simp] theorem compactBoundaryLiftEvaluation_apply (e : E) (R : ℝ) (x : E)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    compactBoundaryLiftEvaluation e R x h = compactBoundaryLift e R h x := by
  simp only [compactBoundaryLiftEvaluation, smul_apply, smul_eq_mul,
    regularizedTraceEvaluation_apply, compactBoundaryLift, regularizedBoundaryLift]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftBounded
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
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

local instance boundedLiftOpen_r8beb04_1 : Fact (IsOpen (univ : Set E)) := ⟨isOpen_univ⟩
def globalC2Evaluation (x : E) : GlobalC2Holder m α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun W ↦ OAI.Analysis.Normed.Function.Holder.fullValue W x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  } 1 (fun W ↦ by
    change ‖OAI.Analysis.Normed.Function.Holder.fullValue W x‖ ≤ 1 * ‖W‖
    simpa only [one_mul] using OAI.Analysis.Normed.Function.Holder.fullValue_norm_le W x)

@[simp] theorem globalC2Evaluation_apply (x : E) (W : GlobalC2Holder m α) :
    globalC2Evaluation x W = OAI.Analysis.Normed.Function.Holder.fullValue W x := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Dirichlet_Inverse
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem PeriodicQuaternionicData.closed_subset_closure (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    {x | D.defining x ≤ 0} ⊆ closure {x | D.defining x < 0} := by
  rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular D.defining
    (D.defining_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) D.regular]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Lift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The gradient is a bounded linear map from the actual periodic
Dirichlet C²,α space to the Cα space of covectors. The estimate is derived
from the regular boundary, compact transverse geometry, and stored jets. -/

noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance gradientLiftFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientLiftFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_ParameterBaseAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Matrix.Norms.Elementwise

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4
attribute [local instance] OAI.Analysis.PDE.Schauder.latticeJetsDualGroup OAI.Analysis.PDE.Schauder.latticeJetsDualSpace
  OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Dirichlet_ParameterFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise Topology

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Schauder.latticeJetsDualGroup OAI.Analysis.PDE.Schauder.latticeJetsDualSpace
  OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_4 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_4 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_5_r8beb04_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_5_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupC2HolderCoordinateSpaceOfNatNatRealOfPredLtDefiningLe_1 : NormedAddCommGroup H := inferInstance
local instance instNormedSpaceRealC2HolderCoordinateSpaceOfNatNatOfPredLtDefiningLe_1 : NormedSpace ℝ H := inferInstance

end OAI.Analysis.Fourier.WavePackets
end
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

noncomputable def farWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2 - nearWave φ h f q

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FlowInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {Z T E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def flowInverse (Φ : T × E → E) (Ψ : E → E) (t : T) (y : E) : E :=
  OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t (Ψ y)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_CapPhase
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

@[simp] theorem capAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : capAxis c i.succ = c i := by
  simp [capAxis]

def capLinearPhase {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  (ξ 0)*‖capAxis c‖ + γ*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖)

/-- A twice-rationalized phase remainder. Unlike division by γ², this
formula is smooth at γ=0 on the positive axial half-space. -/
def capPhaseRemainder {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  let r := (ξ 0)*‖capAxis c‖
  let q := inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖
  let D := ‖angularChartRescale γ c ξ‖+r
  ‖capTransverse ξ‖^2/D-q*(2*r*q+γ*‖capTransverse ξ‖^2)/D^2

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_CapSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology

def capWaveFamily {d : ℕ} (b : Space (d+1) → ℂ)
    (p : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1)) : ℂ :=
  angularChartFamily b (p.1.2,p.2) *
    Complex.exp (-Complex.I * (p.1.1*capPhaseRemainder p.1.2.1 p.1.2.2 p.2 : ℝ))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_Modulation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

theorem capTransverse_add {d : ℕ} (x y : Space (d+1)) :
    capTransverse (x+y) = capTransverse x+capTransverse y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem capTransverse_smul {d : ℕ} (c : ℝ) (x : Space (d+1)) :
    capTransverse (c • x) = c • capTransverse x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

def capLinearPhaseLinear {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →ₗ[ℝ] ℝ where
  toFun := capLinearPhase γ c
  map_add' x y := by
    simp only [capLinearPhase,PiLp.add_apply,capTransverse_add,inner_add_right,add_div]
    ring
  map_smul' a x := by
    simp only [capLinearPhase,PiLp.smul_apply,capTransverse_smul,real_inner_smul_right,
      smul_eq_mul,RingHom.id_apply]
    ring

def capLinearPhaseCLM {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →L[ℝ] ℝ :=
  (capLinearPhaseLinear γ c).toContinuousLinearMap

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowFamily
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

/-- The removable exponential quotient, already divided by its small parameter. -/
def lowWaveFamily {n : ℕ} (b χ : Space n → ℂ)
    (p : (ℝ × ℝ) × Space n) : ℂ :=
  b p.2 * χ (p.1.2 • p.2) * (-Complex.I * (p.1.1 * ‖p.2‖ : ℝ)) *
    dslope Complex.exp 0 (-Complex.I * (p.1.1 * p.1.2 * ‖p.2‖ : ℝ))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowAnnulus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

def lowWaveAnnulus {n : ℕ} (b χ : Space n → ℂ) (r T : ℝ) (ξ : Space n) : ℂ :=
  b (r⁻¹ • ξ) * χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ)) - 1)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

def inwardAnnulus {n : ℕ} (ξ : Space n) : ℂ := OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ)

def lowRemainder {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) : ℂ :=
  χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) * OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

def lowCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
def highCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Homogeneity
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

attribute [local instance] OAI.Analysis.Fourier.WavePackets.homogeneityCircleMeasureSpace
local instance homogeneityCircleHaar_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance homogeneityCircleProbability_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
@[simp] theorem periodicHalfWave_zero {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) :
    periodicHalfWave φ h t (0 : UnitAddTorus (Fin n) → ℂ) = 0 := by
  funext x
  simp [periodicHalfWave, UnitAddTorus.mFourierCoeff]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Logarithmic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

attribute [local instance] OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_6
local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_6_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_6_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
/-- The periodic logarithmic estimate, stated separately so that the transfer
theorem does not misrepresent this still independent analytic proposition as proved. -/
def PeriodicLogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g →
      MemLp g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (periodicSpacetimeMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_Pushback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseFamily_preserves_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : E) :
    r (ParameterDeformation.inverseFamily Φ t y) < 0 ↔ r y < 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

def packetFlowInverse (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (t : T) : E → E :=
  flowInverse D.map (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)) t

def packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (t : T) (w : X) : E → ℝ :=
  OAI.Analysis.PDE.Schauder.physicalPushback (fun y => packetPaddedBackground n a ha lam (z,y))
    (packetFlowInverse D a z₀ z t) w

omit [CompleteSpace T] in
theorem packetFlowInverse_into_domain (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    r (packetFlowInverse D a z₀ z t y) < 0 := by
  apply (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_preserves_domain (D.bijective t ht) (D.open_domain t ht) _).mpr
  exact paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PeriodicDirichletAssembly
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

/-- Convert an actual smooth solution for the full potential to the
zero-boundary correction used in the periodic Dirichlet theorem. -/
def PeriodicQuaternionicData.solutionOfPotential
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ)
    (hb : ∀ x, D.defining x = 0 → ψ x = D.background x)
    (hpos : ∀ x, D.defining x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, D.defining x ≤ 0 →
      OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = D.density x) :
    PeriodicQuaternionicSolution D where
  u := ψ - D.background
  smooth := hψ.sub D.background_smooth
  periodic := by
    intro x l
    change ψ _ - D.background _ = ψ x - D.background x
    rw [hp x l, D.background_periodic x l]
  boundary := by
    intro x hx
    exact sub_eq_zero.mpr (hb x hx)
  admissible := by
    have h : (fun y => D.background y + (ψ - D.background) y) = ψ := by
      funext y
      simp
    intro x hx
    rw [h]
    exact hpos x hx.le
  equation := by
    have h : (fun y => D.background y + (ψ - D.background) y) = ψ := by
      funext y
      simp
    intro x hx
    rw [h]
    exact heq x hx.le

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_Solution
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- An actual smooth periodic zero-boundary solution at one parameter of
the affine density path. This records solutions; it does not postulate any. -/
structure SmoothPathSolution {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : CoordinateSpace n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : LatticePeriodic e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_Gradient_Field
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance gradientFieldFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientFieldFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_DirichletFourthSourceHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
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

def pair (a : HolderMap X E α) (b : HolderMap X F α) : HolderMap X (E × F) α :=
  HolderMap.map (ContinuousLinearMap.inl ℝ E F) a + HolderMap.map (ContinuousLinearMap.inr ℝ E F) b

@[simp] theorem value_pair (a : HolderMap X E α) (b : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.pair a b) x = (HolderMap.value a x, HolderMap.value b x) := by
  simp [HolderMap.pair]

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_DirichletFourthExponent
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Loss of Hölder exponent preserves the actual periodic forcing. -/
noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {K : Set E} {α : ℝ} {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}

def LatticeHolderSpace.lowerHalf (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    LatticeHolderSpace (K := K) (α := α/2) e lat :=
  ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα f.val, f.property⟩

omit [Fintype ι] in
@[simp] theorem LatticeHolderSpace.value_lowerHalf (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (f.lowerHalf hα).val = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val := rfl

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_CoefficientJet
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore cofactor and its spatial derivative as smooth functions
of the second and third jets, with uniform Hölder bounds on bounded jet sets. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ}
local notation "E" => CoordinateSpace n 4
local notation "H2" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "H3" => (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetThirdSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixGroup
local instance coefficientJetMatrixSpace :
    NormedSpace ℝ (E →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))

local instance coefficientJetDerivativeGroup_r8beb04_1 :
    NormedAddCommGroup (H2 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (H2 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance coefficientJetDerivativeSpace_r8beb04_1 :
    NormedSpace ℝ (H2 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (H2 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
def mooreCoefficientJetMap (H : H2) : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  mooreRealMatrix (secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots H)

@[simp] theorem mooreCoefficientJetMap_actual (u : E → ℝ) (x : E) :
    mooreCoefficientJetMap (fderiv ℝ (fderiv ℝ u) x) =
      mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := rfl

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

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local notation "E" => CoordinateSpace n 4
attribute [local instance] sourceBoundMatrixValueGroup sourceBoundMatrixValueSpace
  sourceBoundScalar1Group sourceBoundScalar1Space sourceBoundScalar2Group sourceBoundScalar2Space
  sourceBoundScalar3Group sourceBoundScalar3Space sourceBoundVector1Group sourceBoundVector1Space
  sourceBoundVector2Group sourceBoundVector2Space sourceBoundVector3Group sourceBoundVector3Space
  sourceBoundMatrixGroup sourceBoundMatrixSpace sourceBoundFirstGroup sourceBoundFirstSpace
  sourceBoundRestGroup sourceBoundRestSpace sourceBoundFullGroup sourceBoundFullSpace

abbrev suG1 : NormedAddCommGroup (E →L[ℝ] ℝ) := sourceBoundScalar1Group
abbrev suS1 : NormedSpace ℝ (E →L[ℝ] ℝ) := sourceBoundScalar1Space
attribute [local instance] suG1 suS1
abbrev suG2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := sourceBoundScalar2Group
abbrev suS2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := sourceBoundScalar2Space
attribute [local instance] suG2 suS2
abbrev suG3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := sourceBoundScalar3Group
abbrev suS3 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := sourceBoundScalar3Space
attribute [local instance] suG3 suS3
abbrev suV1 : NormedAddCommGroup (E →L[ℝ] E) := sourceBoundVector1Group
abbrev suW1 : NormedSpace ℝ (E →L[ℝ] E) := sourceBoundVector1Space
attribute [local instance] suV1 suW1
abbrev suV2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := sourceBoundVector2Group
abbrev suW2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := sourceBoundVector2Space
attribute [local instance] suV2 suW2
abbrev suV3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := sourceBoundVector3Group
abbrev suW3 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := sourceBoundVector3Space
attribute [local instance] suV3 suW3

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
local instance uniformClassicalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformClassicalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Rough_Packet_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

/-- Independently chosen genuine smooth fiber solutions, together with the
locally uniform barriers inherited from the literal moving-fiber data.
No parameter regularity is included in this structure. -/
structure PaddedSolutionFamily (dim : ℕ) (a : ℝ)
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ ((Fin (dim + 1) → ℝ) × (Fin (dim + 1) → ℝ)))
    (B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (dim + 1) 4 → ℝ) where
  data : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit dim) b
  solution : ∀ z, PeriodicQuaternionicSolution (data z)
  physical : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, PaddedPhysicalDataAt a z B F (data z)
  barriers : ∀ z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ C c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ closedBall z₀ ρ, ∀ x,
        paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
          C * paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ (solution z).u x ∧
          (solution z).u x ≤ c * paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x

namespace PaddedSolutionFamily

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "T" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4

variable {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
  (S : PaddedSolutionFamily d a b B F)

/-- The actual chosen solution in physical moving-fiber coordinates. -/
def physicalValue (p : T × E) : ℝ := (S.solution p.1).u p.2

/-- Pull the independently chosen solutions to one fixed reference fiber. -/
def referenceValue (z₀ : T) (p : T × E) : ℝ :=
  (S.solution p.1).u
    (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)

end PaddedSolutionFamily

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Rough_Packet_Unpadding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def unpadPacketFunction (d : ℕ)
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  g ((OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1,
    insertFourth (d + 1) (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).2)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Jacobian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- The time/spatial decomposition as a genuine linear equivalence. -/
def timeSpatialSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ₗ[ℝ]
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := {
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [Prod.snd_add, PiLp.add_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).1 = c • (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).2 (i, α) = c * (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α)
        simp only [PiLp.smul_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, smul_eq_mul]
  }

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Flux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise

def latticeWavePart {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.cutoffCurrent OAI.Analysis.Calculus.Current.phaseCutoff a
    (OAI.Analysis.Calculus.Current.averagedWaveCurrent (latticeKernelMeasure L h) (latticeCubeShift L) κ cR cI v) x z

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

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise

def packetErrorConstant (n : ℕ) (G C : ℝ) : ℝ :=
  ((n : ℝ) + 3) * packetFluxConstant (n + 1) * G *
    OAI.Analysis.PDE.Green.physicalCutoffConstant (packetSpatialCoordinates n) * C

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped Topology

def packetFrame {d : ℕ} (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) :
    OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).trans (R.trans (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SpectralPolynomial
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration

local instance spectralPolynomialCircleMeasureSpace_r8beb04_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance spectralPolynomialCircleHaar_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance spectralPolynomialCircleProbability_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    C(UnitAddTorus (Fin n), ℂ) :=
  OAI.Analysis.PDE.Concentration.torusIndexedWave (fun k : s => k.val)
    (fun k => φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ProjectedSector
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

attribute [local instance] OAI.Analysis.PDE.Concentration.projectedSectorCircleMeasureSpace
local instance projectedSectorCircleHaar_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance projectedSectorCircleProbability_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
/-- The concrete packet Dirichlet problem attached to the Fourier
coefficients of a finite sector projection. -/
abbrev SectorPolynomialSolution {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h L : ℝ) (s : Finset (Fin (n + 2) → ℤ))
    (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ) (f : UnitAddTorus (Fin (n + 2)) → ℂ) :=
  let κ := fun j : s => gaussianFrequencyK (orientedPeriodicFrequency R j.val)
  let v := fun j : s => realGaussianVelocity (orientedPeriodicFrequency R j.val)
  let a := fun j : s => φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency j.val) * UnitAddTorus.mFourierCoeff f j.val
  let P := packetSupNorm κ (fun j => (a j).re) (fun j => (a j).im) v
  PhysicalPacketSolution R.toContinuousLinearEquiv h (h * L) κ
    (fun j => P⁻¹ * (a j).re) (fun j => P⁻¹ * (a j).im) v (largeBackground (n + 1) h)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorFromPDE
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ENNReal

attribute [local instance] OAI.Analysis.Fourier.WavePackets.sectorFromPDECircleMeasureSpace
local instance sectorFromPDECircleHaar_r8beb04_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorFromPDECircleProbability_r8beb04_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
/-- Existence of the actual smooth periodic Dirichlet solutions used in
the proof. This is a PDE assertion, not a local-smoothing estimate. -/
def PositivePacketSolvability (n : ℕ) : Prop :=
  ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h L : ℝ),
    0 < h → 1 ≤ L → h * L ≤ 1 / 4 →
    ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : Space (n + 2) → ℂ),
      (∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
        Nonempty (OAI.Analysis.PDE.Concentration.SectorPolynomialSolution R h L s φ f)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_SectorPacketParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

def packetParameterOne : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 := EuclideanSpace.single (0,1) 1

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointBase
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

def jointBCFDerivative {K : Set E} (a : Z → K →ᵇ F)
    (b : Z → K →ᵇ (E →L[ℝ] F)) (p : Z × E) : Z × E →L[ℝ] F :=
  ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)).coprod
    (boundedZeroExtension (b p.1) p.2)

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointLinear
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstJetGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstJetSpace
local instance secondJetGroup_r8beb04_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance secondJetSpace_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
def jointJetDerivative {K : Set E} (L₀ : H →L[ℝ] (K →ᵇ F))
    (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F))) (u : Z → H) (p : Z × E) :
    Z × E →L[ℝ] F :=
  ((zeroEvalCLM K p.2).comp (L₀.comp (fderiv ℝ u p.1))).coprod
    (boundedZeroExtension (L₁ (u p.1)) p.2)

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointClosed
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

local instance closedJointGroup : NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.closedJointFirstGroup
local instance closedJointFirstSpace_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedJointSecondGroup_r8beb04_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedJointSecondSpace_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedJointSpace : NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderJointExtension
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

local instance extensionJetGroup : NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.extensionFirstGroup
local instance extensionFirstSpace_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extensionSecondGroup_r8beb04_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionSecondSpace_r8beb04_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionJetSpace : NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end


