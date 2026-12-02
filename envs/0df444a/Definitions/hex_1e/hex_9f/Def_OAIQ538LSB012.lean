-- Prove2me | Definitions.hex_1e.hex_9f.Def_OAIQ538LSB012
-- name    : OAIQ538LSB012
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:11:32.629329+00:00
-- url     : https://prove2.me/theorems/1e9fcbc6-3b99-5704-a2e8-e4c760386417
-- title:
--   Definitions bundle OAIQ538LSB012 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 688 declarations of OpenAI's Lean: 450 definitions, 5 inductive types or structures, 2 instances and 231 theorems. The definitions and types are `OAI.Analysis.Calculus.Coefficients.coefficientFirstNormedGroup`, `OAI.Analysis.Calculus.Coefficients.coefficientFirstNormedSpace`, `OAI.Analysis.Calculus.Coefficients.coefficientSecondNormedGroup`, `OAI.Analysis.Calculus.Coefficients.coefficientSecondNormedSpace`, `OAI.Analysis.Calculus.Coefficients.firstENormedGroup`, `OAI.Analysis.Calculus.Coefficients.firstENormedSpace`, `OAI.Analysis.Calculus.Coefficients.firstFNormedGroup`, `OAI.Analysis.Calculus.Coefficients.firstFNormedSpace`, `OAI.Analysis.Calculus.Coefficients.smoothField`, `OAI.Analysis.Calculus.Current.CurrentSpace`, `OAI.Analysis.Calculus.Current.Index`, `OAI.Analysis.Calculus.Current.SpatialCube`, `OAI.Analysis.Calculus.Current.SpatialSpace`, `OAI.Analysis.Calculus.Current.admissibleRatios`, `OAI.Analysis.Calculus.Current.averagedWaveCurrent`, `OAI.Analysis.Calculus.Current.backgroundHessian`, `OAI.Analysis.Calculus.Current.barD`, `OAI.Analysis.Calculus.Current.barDirectional`, `OAI.Analysis.Calculus.Current.baseFiberJacobian`, `OAI.Analysis.Calculus.Current.complexBarDirectional`, `OAI.Analysis.Calculus.Current.complexK`, `OAI.Analysis.Calculus.Current.complexKCLM`, `OAI.Analysis.Calculus.Current.crossImag`, `OAI.Analysis.Calculus.Current.crossPhase`, `OAI.Analysis.Calculus.Current.crossReal`, `OAI.Analysis.Calculus.Current.currentColumn`, `OAI.Analysis.Calculus.Current.currentDirection`, `OAI.Analysis.Calculus.Current.currentMatrix`, `OAI.Analysis.Calculus.Current.currentNonzeroDomain`, `OAI.Analysis.Calculus.Current.cutoffCurrent`, `OAI.Analysis.Calculus.Current.distanceSlope`, `OAI.Analysis.Calculus.Current.energySlope`, `OAI.Analysis.Calculus.Current.fiberCofactor`, `OAI.Analysis.Calculus.Current.fiberDefining`, `OAI.Analysis.Calculus.Current.fiberDenominator`, `OAI.Analysis.Calculus.Current.fiberGradient`, `OAI.Analysis.Calculus.Current.fiberHessian`, `OAI.Analysis.Calculus.Current.fiberInverse`, `OAI.Analysis.Calculus.Current.fiberJacobian`, `OAI.Analysis.Calculus.Current.fiberKernelVector` and 415 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `Calculus_Coefficients_Basic`, `Calculus_Coefficients_Cofactor`, `Calculus_Coefficients_Isometry`, `Calculus_Current_Algebra`, `Calculus_Current_Amplitudes`, `Calculus_Current_AverageCompact`, `Calculus_Current_BoundaryDecay`, `Calculus_Current_Coefficients`, `Calculus_Current_Coordinates`, `Calculus_Current_Cutoff`, `Calculus_Current_Divergence`, `Calculus_Current_Expansion`, `Calculus_Current_Fiber`, `Calculus_Current_Fiber_Coercivity`, `Calculus_Current_Fiber_Cofactor`, `Calculus_Current_Fiber_Ellipticity`, `Calculus_Current_Fiber_Height`, `Calculus_Current_Fiber_Hessian`, `Calculus_Current_Fiber_Kernel`, `Calculus_Current_Fiber_Normal`, `Calculus_Current_Fiber_Quaternion`, `Calculus_Current_Fiber_Rescale`, `Calculus_Current_Fiber_Time`, `Calculus_Current_Fiber_TimeBounds`, `Calculus_Current_Flux`, `Calculus_Current_Holomorphic`, `Calculus_Current_Kernel`, `Calculus_Current_MovingFrame`, `Calculus_Current_Pairs`, `Calculus_Current_Periodization`, `Calculus_Current_Phase`, `Calculus_Current_Physical_Background`, `Calculus_Current_Physical_Compact`, `Calculus_Current_Physical_Fiber`, `Calculus_Current_Physical_Hessian`, `Calculus_Current_Physical_Inverse`, `Calculus_Current_Physical_Jacobian`, `Calculus_Current_Physical_Parameters`, `Calculus_Current_Physical_Volume`, `Calculus_Current_Quaternion`, `Calculus_Current_RadialBounds`, `Calculus_Current_Regularized`, `Calculus_Current_RegularizedDivergence`, `Calculus_Current_Smooth`, `Calculus_Current_Strong`, `Calculus_Current_Transverse`, `Calculus_Current_Wave`, `Calculus_Current_WaveDivergence`, `Calculus_Current_Wirtinger`, `Calculus_FiniteExtension_Halfspace_Extension_Map`, `Calculus_FiniteExtension_Halfspace_Extension_Taylor`, `Calculus_Quaternion_Algebra`, `Calculus_Quaternion_CofactorSymbol`, `Calculus_Quaternion_CompactAverage`, `Calculus_Quaternion_CurrentIntegral`, `Calculus_Quaternion_DirectionalHessian`, `Calculus_Quaternion_Holomorphic`, `Calculus_Quaternion_IndexedCofactor`, `Calculus_Quaternion_Polarization`, `Calculus_Quaternion_ThirdTensor`, `Calculus_SmoothExtension_HalfspaceCoefficients`, `Calculus_SmoothExtension_HalfspaceMoments`, `Calculus_SmoothExtension_HalfspaceReflection`, `Calculus_SmoothExtension_Periodic_Extension_Lattice`, `Calculus_SmoothExtension_Periodic_Extension_Sum`, `Calculus_SmoothExtension_Periodic_TangentPeriodization`, `Fourier_BesselPotential_SchwartzMultiplier`, `Fourier_BochnerRiesz_Annular`, `Fourier_BochnerRiesz_Dilation`, `Fourier_BochnerRiesz_Projection`, `Fourier_BochnerRiesz_TimeReversal`, `Fourier_LocalSmoothing_Definitions`, `Fourier_LocalSmoothing_DyadicCutoff`, `Fourier_LocalSmoothing_DyadicWeights`, `Fourier_LocalSmoothing_Interpolation_Endpoints`, `Fourier_LocalSmoothing_Interpolation_High`, `Fourier_LocalSmoothing_Interpolation_LocalSmoothingLowFrequencyCore`, `Fourier_LocalSmoothing_Interpolation_Scale`, `Fourier_LocalSmoothing_Interpolation_Wave`, `Fourier_LocalSmoothing_L2`, `Fourier_Restriction_Truncation`, `Fourier_SquareFunction_ConvolutionRegularity`, `Fourier_SquareFunction_Shell`, `Fourier_WavePackets_AngularRescaling`, `Fourier_WavePackets_CombinedJet`, `Fourier_WavePackets_Dirichlet_ParameterBase`, `Fourier_WavePackets_FlowCoefficients`, `Fourier_WavePackets_Half_Wave_CapPhase`, `Fourier_WavePackets_Logarithmic`, `Fourier_WavePackets_Oscillatory`, `Fourier_WavePackets_Packet_Coefficients`, `Fourier_WavePackets_PaddedSmoothFamilyBarriers`, `Fourier_WavePackets_PaddedTrivialization`, `Fourier_WavePackets_PaddingLattice`, `Fourier_WavePackets_Periodic`, `Fourier_WavePackets_PeriodicDirichlet`, `Fourier_WavePackets_PhysicalTrivialization`, `Fourier_WavePackets_PulledCoefficients`, `Fourier_WavePackets_QuaternionPadding`, `Fourier_WavePackets_TransportExtension`, `Fourier_WavePackets_TransportJets`, `Fourier_WavePackets_Uniform`, `Fourier_Wave_Basic`, `Moore_Basic`, `Moore_Cofactor`, `Moore_Derivative`, `Moore_Rank_One`, `Normed_Function_Holder_Banach`, `Normed_Function_Holder_Banach_Bilinear`, `Normed_Function_Holder_Banach_Construct`, `Normed_Function_Holder_Banach_Interpolation`, `Normed_Function_Holder_Banach_Linear`, `Normed_Function_Holder_Banach_Maps`, `Normed_Function_Holder_Banach_Norm`, `Normed_Function_Holder_Banach_Operator`, `Normed_Function_Holder_Banach_Polynomial`, `Normed_Function_Holder_C2HolderBanach`, `Normed_Function_Holder_C2HolderCompactLimit`, `Normed_Function_Holder_C2HolderConstruct`, `Normed_Function_Holder_C2HolderDirichlet`, `Normed_Function_Holder_C2HolderLattice`, `Normed_Function_Holder_C2HolderNorm`, `Normed_Function_Holder_C2HolderOperator`, `Normed_Function_Holder_DerivativeBanach`, `Normed_Function_Holder_Moore`, `Normed_Function_Holder_MooreDerivative`, `Normed_Function_Sobolev_Reflection_Coefficients`, `PDE_Concentration_ActualEnergy`, `PDE_Concentration_AwayZeroExtension`, `PDE_Concentration_CurrentCovariance`, `PDE_Concentration_CurrentTransform`, `PDE_Concentration_Cylinder_Calculus`, `PDE_Concentration_EnergyCoordinates`, `PDE_Concentration_Lattice_Chart`, `PDE_Concentration_Lattice_Current`, `PDE_Concentration_Lattice_FiberMap`, `PDE_Concentration_Lattice_Scale`, `PDE_Concentration_NullCoordinates`, `PDE_Concentration_NullCurrent`, `PDE_Concentration_NullRotation`, `PDE_Concentration_Packet_PeriodBasis`, `PDE_Concentration_Physical_Background`, `PDE_Concentration_Physical_Coordinates`, `PDE_Concentration_Physical_Current`, `PDE_Concentration_Physical_Extension`, `PDE_Concentration_Physical_LatticeChart`, `PDE_Concentration_Physical_LatticeCurrent`, `PDE_Concentration_Physical_Matrix`, `PDE_Concentration_Physical_Periodicity`, `PDE_Concentration_Physical_RankOne`, `PDE_Concentration_Physical_Vector`, `PDE_Concentration_SpatialLatticeCell`, `PDE_Concentration_SpatialSplit`, `PDE_Dirichlet_Boundary_UniformClassical`, `PDE_Dirichlet_C2HolderQuaternion`, `PDE_Dirichlet_CompactLimit`, `PDE_Dirichlet_CoordinateTransport`, `PDE_Dirichlet_Covariance`, `PDE_Dirichlet_Hessian`, `PDE_Dirichlet_HessianMapNorm`, `PDE_Dirichlet_MatrixTransport`, `PDE_Dirichlet_Moore_Divergence`, `PDE_Dirichlet_Periodic_Calculus`, `PDE_Dirichlet_Periodic_Representatives`, `PDE_Dirichlet_Quaternion`, `PDE_Dirichlet_RigidMotion`, `PDE_Dirichlet_Rough_Parameter_GeometricFamilies`, `PDE_Dirichlet_Rough_Parameter_InverseJets`, `PDE_Elliptic_Boundary_CommutatorHolder`, `PDE_Elliptic_Boundary_Third_Holder`, `PDE_Green_ActualSmooth`, `PDE_Green_EuclideanCell`, `PDE_Green_FiberCoordinates`, `PDE_Green_Physical_CellGeometry`, `PDE_Green_Physical_Fubini`, `PDE_Green_ProductVolume`, `PDE_Schauder_Calculus_LatticeJets`, `PDE_Schauder_Calculus_Schauder_BanachData`, `PDE_Schauder_Calculus_Schauder_HolderPullback`, `PDE_Schauder_Calculus_Schauder_LowerHolder`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ538LSB000`.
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

section
-- module Solutions.OAIQ538LS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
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

abbrev DistinctPairs (X : Type*) := {p : X × X // p.1 ≠ p.2}

variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Hölder function together with its bounded continuous difference quotient.
The graph norm is the maximum of the supremum norm and the Hölder seminorm. -/
def holderGraph (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (DistinctPairs X →ᵇ F)) where
  carrier := {p | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr q
    change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
      (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
    rw [smul_add, hp q, hr q]
    abel
  smul_mem' := by
    intro c p hp q
    change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
      c • p.1 q.val.1 - c • p.1 q.val.2
    rw [smul_comm, hp q, smul_sub]

abbrev HolderMap (α : ℝ) : Type _ := ↥(holderGraph X F α)

variable {X F}

namespace HolderMap

variable {α : ℝ}

def value (f : HolderMap X F α) : X →ᵇ F := f.val.1

theorem value_norm_le (f : HolderMap X F α) : ‖HolderMap.value f‖ ≤ ‖f‖ :=
  le_max_left _ _

theorem norm_value_le (f : HolderMap X F α) (x : X) : ‖HolderMap.value f x‖ ≤ ‖f‖ :=
  ((HolderMap.value f).norm_coe_le_norm x).trans (HolderMap.value_norm_le f)

theorem norm_sub_le (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.value f x - HolderMap.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : DistinctPairs X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)

end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Construct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

def differenceQuotient (α : ℝ) (f : X → F) (q : DistinctPairs X) : F :=
  ((dist q.val.1 q.val.2) ^ α)⁻¹ • (f q.val.1 - f q.val.2)

theorem continuous_differenceQuotient {α : ℝ} (hα : 0 ≤ α) {f : X → F}
    (hf : Continuous f) : Continuous (differenceQuotient α f) := by
  have hd : Continuous (fun q : DistinctPairs X ↦ dist q.val.1 q.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hw : Continuous (fun q : DistinctPairs X ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹) :=
    ((Real.continuous_rpow_const hα).comp hd).inv₀
      (fun q ↦ (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne')
  exact hw.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))

theorem norm_differenceQuotient_le {α C : ℝ} {f : X → F}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) (q : DistinctPairs X) :
    ‖differenceQuotient α f q‖ ≤ C := by
  have hw : 0 < (dist q.val.1 q.val.2) ^ α :=
    Real.rpow_pos_of_pos (dist_pos.mpr q.property) α
  unfold differenceQuotient
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ ((dist q.val.1 q.val.2) ^ α)⁻¹ * (C * (dist q.val.1 q.val.2) ^ α) :=
      mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr hw.le)
    _ = C := by field_simp

namespace HolderMap

/-- Insert an actual bounded continuous Hölder function into the complete graph space. -/
def ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : HolderMap X F α := by
  let q : DistinctPairs X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)
  refine ⟨(f, q), ?_⟩
  intro p
  change (dist p.val.1 p.val.2) ^ α •
      (((dist p.val.1 p.val.2) ^ α)⁻¹ • (f p.val.1 - f p.val.2)) = _
  rw [smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property) α).ne', one_smul]

theorem norm_ofBounded_le {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    ‖HolderMap.ofBounded hα f hf‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC
    (norm_differenceQuotient_le hf)

theorem value_injective {α : ℝ} : Function.Injective (HolderMap.value (X := X) (F := F) (α := α)) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · exact hfg
  · apply BoundedContinuousFunction.ext
    intro q
    have heval (x) : f.val.1 x = g.val.1 x := congrArg (fun h : X →ᵇ F ↦ h x) hfg
    have h : (dist q.val.1 q.val.2) ^ α • f.val.2 q =
        (dist q.val.1 q.val.2) ^ α • g.val.2 q := by
      rw [f.property q, g.property q, heval, heval]
    have hw : (dist q.val.1 q.val.2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne'
    have hi := congrArg (fun z : F ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi

end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

theorem norm_le_of_bounds {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : HolderMap X F α)
    (hv : ∀ x, ‖HolderMap.value f x‖ ≤ C)
    (hh : ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = HolderMap.ofBounded hα (HolderMap.value f) hh := HolderMap.value_injective rfl
  have hb := HolderMap.norm_ofBounded_le hα (HolderMap.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Maps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

@[simp] theorem value_zero : HolderMap.value (0 : HolderMap X F α) = 0 := rfl
@[simp] theorem value_add (f g : HolderMap X F α) : HolderMap.value (f + g) = HolderMap.value f + HolderMap.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : HolderMap X F α) : HolderMap.value (c • f) = c • HolderMap.value f := rfl

def valueLinear : HolderMap X F α →ₗ[ℝ] (X →ᵇ F) where
  toFun := HolderMap.value
  map_add' := HolderMap.value_add
  map_smul' := HolderMap.value_smul

/-- Forgetting the Hölder seminorm is a norm-decreasing linear map. -/
def valueCLM : HolderMap X F α →L[ℝ] (X →ᵇ F) :=
  (HolderMap.valueLinear (X := X) (F := F) (α := α)).mkContinuous 1 (by
    intro f
    change ‖HolderMap.value f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using HolderMap.value_norm_le f)

@[simp] theorem valueCLM_apply (f : HolderMap X F α) : HolderMap.valueCLM f = HolderMap.value f := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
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

/-- Standard faithful complex representation of the real quaternions. -/
def quaternionMatrix (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

theorem quaternionMatrix_add (p q : Quaternion ℝ) :
    quaternionMatrix (p + q) = quaternionMatrix p + quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix] <;> ring

/-- Complexification of a rectangular quaternionic matrix in interleaved order. -/
def complexify {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  fun i j => quaternionMatrix (A i.1 j.1) i.2 j.2

/-- The standard complex symplectic block, with Pfaffian normalized to one. -/
def symplecticUnit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def skewQuaternion (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  quaternionMatrix q * symplecticUnit

/-- Block form of `χ(A) J`, in interleaved order. -/
def skewComplexify {n : Type*} (A : Matrix n n (Quaternion ℝ)) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  fun i j => skewQuaternion (A i.1 j.1) i.2 j.2

/-- Explicit Pfaffian polynomial on paired indices. The normalization divides
out the `2^n n!` choices of orientation and ordering of the matching pairs. -/
noncomputable def pfaffian (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))

/-- Signed Moore determinant candidate, defined by the explicit Pfaffian
polynomial. Proving its full determinant identities remains separate work. -/
noncomputable def mooreDet (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffian n (skewComplexify A)).re

theorem skewQuaternion_smul (c : ℝ) (q : Quaternion ℝ) :
    skewQuaternion (c • q) = (c : ℂ) • skewQuaternion q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Rank_One
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affineness of the signed quaternionic determinant polynomial. -/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

theorem skewComplexify_add {I : Type*} (A B : Matrix I I (Quaternion ℝ)) :
    skewComplexify (A + B) = skewComplexify A + skewComplexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ((quaternionMatrix (A i j + B i j)) * symplecticUnit) a b = _
  rw [quaternionMatrix_add, Matrix.add_mul]
  rfl

theorem skewComplexify_real_smul {I : Type*} (A : Matrix I I (Quaternion ℝ)) (s : ℝ) :
    skewComplexify (s • A) = (s : ℂ) • skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (skewQuaternion_smul s (A i j))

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

/-- Explicit differential of the Pfaffian polynomial. -/
noncomputable def pfaffianDifferential (n : ℕ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
        N (σ (i, 0)) (σ (i, 1))

theorem pfaffianDifferential_add (n : ℕ)
    (M N P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (N + P) =
      pfaffianDifferential n M N + pfaffianDifferential n M P := by
  simp [pfaffianDifferential, mul_add, Finset.sum_add_distrib]

theorem pfaffianDifferential_smul (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (c • N) = c * pfaffianDifferential n M N := by
  have hg (a : ℂ) (f g : Fin n → ℂ) :
      a * (∑ i, f i * (c * g i)) = c * (a * ∑ i, f i * g i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [pfaffianDifferential, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact hg _ _ _

/-- Each scalar entry of the quaternion-to-skew representation is real-linear. -/
def skewQuaternionEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := skewQuaternion q a b
  map_add' p q := by
    unfold skewQuaternion
    rw [quaternionMatrix_add, Matrix.add_mul]
    rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (skewQuaternion_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h

noncomputable def skewQuaternionEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (skewQuaternionEntryLinear a b).toContinuousLinearMap

/-- Real differential of the signed Moore determinant. -/
noncomputable def mooreDifferential (n : ℕ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffianDifferential n (skewComplexify A) (skewComplexify D)).re

theorem mooreDifferential_add (n : ℕ)
    (A D E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (D + E) = mooreDifferential n A D + mooreDifferential n A E := by
  simp only [mooreDifferential, skewComplexify_add, pfaffianDifferential_add, Complex.add_re]

theorem mooreDifferential_smul (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (c • D) = c * mooreDifferential n A D := by
  simp only [mooreDifferential, skewComplexify_real_smul, pfaffianDifferential_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Algebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebraic quaternionic Hessian and current identities from
`sections/calculus.tex` and `sections/current.tex`.

`hessianMap` acts on an ordinary real Hessian, exactly as in equation
(quaternionic-hessian), and permits either three or four real slots.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

noncomputable section

abbrev Q := Quaternion ℝ

/-- Quaternionic gradient of a real covector in the chosen slots. -/
def gradientMap {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) (a : m) : Q := ∑ α, ξ (a, α) • e α

/-- The real-linear Hessian map used in the manuscript. -/
def hessianMap {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))

/-- A quaternionic outer product, with the order of multiplication fixed. -/
def outer {m : Type*} (g : m → Q) : Matrix m m Q :=
  fun a b => g a * star (g b)

/-- The four standard quaternionic slots. -/
def fourSlots : Fin 4 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The three real slots used by the current construction. -/
def threeSlots : Fin 3 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]

/-- Symmetry of the real Hessian yields Hermitian symmetry. -/
theorem hessianMap_isHermitian {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    (hessianMap e H).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, hessianMap, star_sum,
    Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [hH.apply]

/-- The Hessian map takes a real rank-one matrix to `g g*`. -/
theorem hessianMap_rankOne {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) :
    hessianMap e (fun a b => ξ a * ξ b) = outer (gradientMap e ξ) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, outer, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]

theorem hessianMap_add {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) :
    hessianMap e (A + B) = hessianMap e A + hessianMap e B := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, add_smul, Finset.sum_add_distrib]

theorem hessianMap_smul {m s : Type*} [Fintype s] (e : s → Q)
    (A : Matrix (m × s) (m × s) ℝ) (c : ℝ) :
    hessianMap e (c • A) = c • hessianMap e A := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, Finset.smul_sum, mul_smul]

/-- Multiplication by an outer product has image in the right span of its column. -/
theorem outer_mulVec {m : Type*} [Fintype m] (g x : m → Q) (a : m) :
    (outer g *ᵥ x) a = g a * ∑ b, star (g b) * x b := by
  simp [Matrix.mulVec, dotProduct, outer, Finset.mul_sum, mul_assoc]

/-- The quadratic form of an outer product is a quaternionic norm square. -/
theorem outer_quadratic {m : Type*} [Fintype m] (g x : m → Q) :
    ∑ a, star (x a) * (outer g *ᵥ x) a =
      star (∑ a, star (g a) * x a) * (∑ a, star (g a) * x a) := by
  simp only [outer_mulVec, star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]

/-- In particular this quadratic form has nonnegative real part. -/
theorem outer_quadratic_nonneg {m : Type*} [Fintype m] (g x : m → Q) :
    0 ≤ (∑ a, star (x a) * (outer g *ᵥ x) a).re := by
  rw [outer_quadratic]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  nlinarith [sq_nonneg (∑ a, star (g a) * x a).re,
    sq_nonneg (∑ a, star (g a) * x a).imI,
    sq_nonneg (∑ a, star (g a) * x a).imJ,
    sq_nonneg (∑ a, star (g a) * x a).imK]

/-- Real coefficients associated to a quaternionic Hermitian form. -/
def realCoefficients {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re

/-- Strong quaternionic divergence evaluated on the first derivative array. -/
def strongDivergence {m s : Type*} [Fintype m] [Fintype s] (e : s → Q)
    (dA : m × s → Matrix m m Q) (b : m) : Q :=
  ∑ a, ∑ α, star (e α) * dA (a, α) a b

end
end OAI.Analysis.Calculus.Quaternion
end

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

abbrev CoordinateSpace (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)

def coordinateVector {m s : ℕ} (i : Fin m × Fin s) : CoordinateSpace m s :=
  EuclideanSpace.single i 1

/-- The ordinary real Hessian in the coordinate orthonormal basis. -/
def realHessian {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (coordinateVector i)) (coordinateVector j)

/-- The manuscript's quaternionic Hessian, applied to actual derivatives. -/
def quaternionHessian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.hessianMap e (realHessian f x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Quaternion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix MatrixOrder

/-- The quaternion-valued quadratic form, with multiplication order fixed. -/
def quaternionForm {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j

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

abbrev Q := Quaternion ℝ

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

def realMatrixAction {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B

def realLift {ι κ : Type*} (H : Matrix ι κ ℝ) : Matrix ι κ Q :=
  H.map (algebraMap ℝ Q)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_HessianMapNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

local instance hessianMatrixOperatorNorm_rc5eb5d_1 {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
def hessianMatrixLinear {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := OAI.Analysis.Calculus.Quaternion.hessianMap e
  map_add' := OAI.Analysis.Calculus.Quaternion.hessianMap_add e
  map_smul' c A := OAI.Analysis.Calculus.Quaternion.hessianMap_smul e A c

def hessianMatrixCLM {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := hessianMatrixLinear e
  cont := (hessianMatrixLinear e).continuous_of_finiteDimensional

end OAI.Analysis.PDE.Dirichlet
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

def zeroExtend {E Y : Type*} [Zero Y] {K : Set E} (f : K → Y) (x : E) : Y := by
  classical
  exact if hx : x ∈ K then f ⟨x, hx⟩ else 0

theorem zeroExtend_apply {E Y : Type*} [Zero Y] {K : Set E}
    (f : K → Y) {x : E} (hx : x ∈ K) : zeroExtend f x = f ⟨x, hx⟩ := by
  simp only [zeroExtend, dite_eq_left hx]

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

def boundedZeroExtension {K : Set E} (f : K →ᵇ F) : E → F := OAI.Analysis.PDE.Dirichlet.zeroExtend (fun x ↦ f x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_apply {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    boundedZeroExtension f x = f ⟨x, hx⟩ := OAI.Analysis.PDE.Dirichlet.zeroExtend_apply _ hx

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_zero {K : Set E} :
    boundedZeroExtension (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_add {K : Set E} (f g : K →ᵇ F) :
    boundedZeroExtension (f + g) = boundedZeroExtension f + boundedZeroExtension g := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]

omit [NormedSpace ℝ E] in
theorem boundedZeroExtension_smul {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    boundedZeroExtension (c • f) = c • boundedZeroExtension f := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]

/-- Compatible value/derivative pairs on a closed domain. The derivative
condition is imposed in its open interior, while both entries are continuous
and bounded on the whole domain. -/
def derivativeGraph {Ω K : Set E} (hΩK : Ω ⊆ K) :
    Submodule ℝ ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  carrier := {p | ∀ x (hx : x ∈ Ω),
    HasFDerivAt (boundedZeroExtension p.1) (p.2 ⟨x, hΩK hx⟩) x}
  zero_mem' := by
    intro x hx
    change HasFDerivAt (boundedZeroExtension (0 : K →ᵇ F)) 0 x
    rw [boundedZeroExtension_zero]
    exact hasFDerivAt_const (0 : F) x
  add_mem' := by
    intro p q hp hq x hx
    change HasFDerivAt (boundedZeroExtension (p.1 + q.1))
      (p.2 ⟨x, hΩK hx⟩ + q.2 ⟨x, hΩK hx⟩) x
    rw [boundedZeroExtension_add]
    exact (hp x hx).add (hq x hx)
  smul_mem' := by
    intro c p hp x hx
    change HasFDerivAt (boundedZeroExtension (c • p.1)) (c • p.2 ⟨x, hΩK hx⟩) x
    rw [boundedZeroExtension_smul]
    exact (hp x hx).const_smul c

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

local instance firstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance firstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance secondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance secondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

abbrev SecondJetAmbient (K : Set E) (α : ℝ) :=
  (K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)) × HolderMap K (E →L[ℝ] E →L[ℝ] F) α

def valueGradientMap (K : Set E) (α : ℝ) :
    SecondJetAmbient (F := F) K α →L[ℝ] ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst

def gradientHessianMap (K : Set E) (α : ℝ) :
    SecondJetAmbient (F := F) K α →L[ℝ]
      ((K →ᵇ (E →L[ℝ] F)) × (K →ᵇ (E →L[ℝ] E →L[ℝ] F))) where
  toFun p := (p.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp continuous_snd.snd)

/-- The two derivative-compatibility conditions define a closed linear
subspace of the value/gradient/Hölder-Hessian product. -/
def secondJetGraph {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    Submodule ℝ (SecondJetAmbient (F := F) K α) :=
  (derivativeGraph (F := F) hΩK).comap (valueGradientMap K α).toLinearMap ⊓
  (derivativeGraph (F := E →L[ℝ] F) hΩK).comap (gradientHessianMap K α).toLinearMap

abbrev C2Holder {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(secondJetGraph (F := F) hΩK α)

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

def value (f : C2Holder (F := F) hΩK α) : K →ᵇ F := f.val.1
def firstDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
def secondDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val.2.2

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderConstruct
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

def boundedRestriction {K : Set E} (f : E → F) (hf : ContinuousOn f K) (C : ℝ)
    (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : K →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K ↦ f x)
    (continuousOn_iff_continuous_domRestrict.mp hf) C (fun x ↦ hC x x.property)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedRestriction_germ {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (f : E → F) (hf : ContinuousOn f K) (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C)
    {x : E} (hx : x ∈ Ω) :
    boundedZeroExtension (boundedRestriction f hf C hC) =ᶠ[𝓝 x] f := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [boundedZeroExtension_apply _ (hΩK hy)]
  rfl

namespace C2Holder

/-- Insert a genuine C² function with bounded value, first and second derivatives
and a Hölder Hessian into the complete C²,α space. -/
def ofContDiff {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
    (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
    (hh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α) :
    C2Holder (F := F) hΩK α := by
  have hf₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf₁.fderiv_right (by norm_num)
  let v := boundedRestriction f hf.continuous.continuousOn M₀ h₀
  let G := boundedRestriction (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁
  let B := boundedRestriction (fderiv ℝ (fderiv ℝ f)) hf₂.continuous.continuousOn M₂ h₂
  let J := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
  refine ⟨(v, G, J), ?_, ?_⟩
  · intro x hx
    change HasFDerivAt (boundedZeroExtension v) (fderiv ℝ f x) x
    exact ((hf.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (boundedRestriction_germ hΩ hΩK f hf.continuous.continuousOn M₀ h₀ hx)
  · intro x hx
    change HasFDerivAt (boundedZeroExtension G) (fderiv ℝ (fderiv ℝ f) x) x
    exact ((hf₁.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (boundedRestriction_germ hΩ hΩK (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁ hx)

section Evaluation

variable {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
  (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
  (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
  (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
  (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
  (hh : ∀ x ∈ K, ∀ y ∈ K,
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α)

@[simp] theorem value_ofContDiff (x : K) :
    C2Holder.value (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = f x := rfl

@[simp] theorem firstDerivative_ofContDiff (x : K) :
    C2Holder.firstDerivative (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = fderiv ℝ f x := rfl

@[simp] theorem secondDerivative_ofContDiff (x : K) :
    C2Holder.secondDerivative (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x =
      fderiv ℝ (fderiv ℝ f) x := rfl

end Evaluation

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderNorm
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

local instance normFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance normFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance normSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

local instance normSecondDerivativeNormedSpace_rc5eb5d_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
@[simp] theorem value_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.value (f - g) = C2Holder.value f - C2Holder.value g := rfl

@[simp] theorem firstDerivative_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (f - g) = C2Holder.firstDerivative f - C2Holder.firstDerivative g := rfl

@[simp] theorem secondDerivative_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (f - g) = C2Holder.secondDerivative f - C2Holder.secondDerivative g := rfl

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

local instance dirichletFirstDerivativeNormedGroup_rc5eb5d_1 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance dirichletFirstDerivativeNormedSpace_rc5eb5d_1 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance dirichletSecondDerivativeNormedGroup_rc5eb5d_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance dirichletSecondDerivativeNormedSpace_rc5eb5d_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
def valueCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ F) where
  toFun := C2Holder.value
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

/-- The zero-Dirichlet condition is imposed on the actual continuous boundary trace. -/
def zeroTrace : Submodule ℝ (C2Holder (F := F) hΩK α) where
  carrier := {f | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
  zero_mem' := by
    change ∀ x : K, x.val ∉ Ω → C2Holder.value (0 : C2Holder (F := F) hΩK α) x = 0
    intro x hx
    rfl
  add_mem' := by
    intro f g hf hg x hx
    change C2Holder.value f x + C2Holder.value g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • C2Holder.value f x = 0
    rw [hf x hx, smul_zero]

end OAI.Analysis.Normed.Function.Holder.C2Holder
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

/-- Periodicity only in the first factor of the chosen coordinate splitting. -/
def LatticePeriodic {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x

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

open OAI.Analysis.Calculus.Quaternion

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
theorem LatticePeriodic.comp {W X : Type*} {f : E → W} (hf : LatticePeriodic e b f)
    (g : W → X) : LatticePeriodic e b (fun x ↦ g (f x)) := by
  intro x l
  exact congrArg g (hf x l)

omit [Fintype ι] in
theorem LatticePeriodic.add {f g : E → ℝ} (hf : LatticePeriodic e b f)
    (hg : LatticePeriodic e b g) : LatticePeriodic e b (fun x ↦ f x + g x) := by
  intro x l
  exact congrArg₂ (· + ·) (hf x l) (hg x l)

omit [Fintype ι] in
theorem LatticePeriodic.smul {f : E → ℝ} (hf : LatticePeriodic e b f) (c : ℝ) :
    LatticePeriodic e b (fun x ↦ c • f x) := hf.comp (fun y ↦ c • y)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

/-- Periodicity for the actual zero-extended functions, with an arbitrary
lattice basis and coordinate splitting. -/
def latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := {f | OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension f)}
  zero_mem' := by
    change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (0 : K →ᵇ ℝ))
    rw [boundedZeroExtension_zero]
    intro x l
    rfl
  add_mem' := by
    intro f g hf hg
    change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (f + g))
    rw [boundedZeroExtension_add]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (c • f))
    rw [boundedZeroExtension_smul]
    exact hf.smul c

def latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (HolderMap K ℝ α) :=
  (latticeBCF e b).comap OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.toLinearMap

abbrev LatticeHolderSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(latticeHolder (K := K) (α := α) e b)

namespace C2Holder

def latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule ℝ (C2Holder (F := ℝ) hΩK α) :=
  C2Holder.zeroTrace ⊓ (latticeBCF e b).comap C2Holder.valueCLM.toLinearMap

/-- The complete domain space used for the periodic Dirichlet inverse. -/
abbrev LatticeDirichletSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff Convolution
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Positive scalar mollification of a Banach-valued field. -/
def smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) : EuclideanSpace ℝ (Fin m) → F :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

end OAI.Analysis.Calculus.Coefficients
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

open OAI.Analysis.Calculus.Quaternion

def coordinateReindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

@[simp] theorem coordinateReindex_symm_apply {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : EuclideanSpace ℝ I) :
    coordinateReindex e.symm (coordinateReindex e x) = x := by
  have he : coordinateReindex e.symm = (coordinateReindex e).symm := by
    exact (LinearIsometryEquiv.piLpCongrLeft_symm e).symm
  rw [he, LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem coordinateReindex_single {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I) (c : ℝ) :
    coordinateReindex e (EuclideanSpace.single i c) = EuclideanSpace.single (e i) c :=
  EuclideanSpace.piLpCongrLeft_single e i c

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Isometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance firstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance firstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance secondENormedGroup_rc5eb5d_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance firstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance firstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Moore_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine quaternionic Hermitian cofactor matrix representing the first
variation, and its positivity on the closed positive cone. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

def quaternionDualVector (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  ⟨L 1, L ⟨0, 1, 0, 0⟩, L ⟨0, 0, 1, 0⟩, L ⟨0, 0, 0, 1⟩⟩

def quaternionEntryLinear {n : ℕ} (i j : Fin n) :
    Quaternion ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun := Matrix.single i j
  map_add' := Matrix.single_add i j
  map_smul' := fun c q ↦ (Matrix.smul_single c i j q).symm

def mooreDifferentialLinear (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := mooreDifferential n A
  map_add' := mooreDifferential_add n A
  map_smul' := fun c D ↦ mooreDifferential_smul n c A D

def rawCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j ↦ star (quaternionDualVector ((mooreDifferentialLinear n A).comp
    (quaternionEntryLinear j i)))

/-- The Hermitian cofactor, defined without invertibility and with the usual
real-trace normalization of the Moore determinant's differential. -/
def mooreCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (rawCofactor n A + (rawCofactor n A)ᴴ)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Linear
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

/-- Postcomposition acts on both the value and the Hölder difference quotient. -/
def map (L : F →L[ℝ] G) (f : HolderMap X F α) : HolderMap X G α := by
  refine ⟨(L.compLeftContinuousBounded X f.val.1,
    L.compLeftContinuousBounded (DistinctPairs X) f.val.2), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • L (f.val.2 q) =
    L (f.val.1 q.val.1) - L (f.val.1 q.val.2)
  rw [← map_smul, f.property q, map_sub]

@[simp] theorem value_map (L : F →L[ℝ] G) (f : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.map L f) x = L (HolderMap.value f x) := rfl

theorem norm_map_le (L : F →L[ℝ] G) (f : HolderMap X F α) : ‖HolderMap.map L f‖ ≤ ‖L‖ * ‖f‖ := by
  change max ‖L.compLeftContinuousBounded X f.val.1‖
    ‖L.compLeftContinuousBounded (DistinctPairs X) f.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (HolderMap.norm_value_le f x) (norm_nonneg L))
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro q
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (norm_nonneg L))

def mapLinear (L : F →L[ℝ] G) : HolderMap X F α →ₗ[ℝ] HolderMap X G α where
  toFun := HolderMap.map L
  map_add' f g := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact map_add L _ _
  map_smul' c f := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact map_smul L _ _

def mapCLM (L : F →L[ℝ] G) : HolderMap X F α →L[ℝ] HolderMap X G α :=
  (HolderMap.mapLinear L).mkContinuous ‖L‖ (HolderMap.norm_map_le L)

@[simp] theorem value_mapCLM (L : F →L[ℝ] G) (f : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.mapCLM L f) x = L (HolderMap.value f x) := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Operator
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

local instance operatorNormedGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance operatorNormedSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance

/-- Pointwise application of a bounded Hölder operator field. -/
def actionValue (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) : X →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ HolderMap.value a x (HolderMap.value f x))
    ((HolderMap.value a).continuous.clm_apply (HolderMap.value f).continuous) (‖a‖ * ‖f‖)
    (fun x ↦ ((HolderMap.value a x).le_opNorm (HolderMap.value f x)).trans
      (mul_le_mul (HolderMap.norm_value_le a x) (HolderMap.norm_value_le f x)
        (norm_nonneg _) (norm_nonneg _)))

theorem action_holder (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.actionValue a f x - HolderMap.actionValue a f y‖ ≤ (2 * ‖a‖ * ‖f‖) * (dist x y) ^ α := by
  have heq : HolderMap.value a x (HolderMap.value f x) - HolderMap.value a y (HolderMap.value f y) =
      (HolderMap.value a x - HolderMap.value a y) (HolderMap.value f x) + HolderMap.value a y (HolderMap.value f x - HolderMap.value f y) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖HolderMap.value a x (HolderMap.value f x) - HolderMap.value a y (HolderMap.value f y)‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖(HolderMap.value a x - HolderMap.value a y) (HolderMap.value f x)‖ +
        ‖HolderMap.value a y (HolderMap.value f x - HolderMap.value f y)‖ := norm_add_le _ _
    _ ≤ ‖HolderMap.value a x - HolderMap.value a y‖ * ‖HolderMap.value f x‖ +
        ‖HolderMap.value a y‖ * ‖HolderMap.value f x - HolderMap.value f y‖ :=
      add_le_add ((HolderMap.value a x - HolderMap.value a y).le_opNorm _) ((HolderMap.value a y).le_opNorm _)
    _ ≤ (‖a‖ * (dist x y) ^ α) * ‖f‖ + ‖a‖ * (‖f‖ * (dist x y) ^ α) := by
      apply add_le_add
      · exact mul_le_mul (HolderMap.norm_sub_le a x y) (HolderMap.norm_value_le f x)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      · exact mul_le_mul (HolderMap.norm_value_le a y) (HolderMap.norm_sub_le f x y)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

def action (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) :
    HolderMap X G α := HolderMap.ofBounded hα (HolderMap.actionValue a f) (HolderMap.action_holder a f)

@[simp] theorem value_action (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) (x : X) : HolderMap.value (HolderMap.action hα a f) x = HolderMap.value a x (HolderMap.value f x) := rfl

theorem norm_action_le (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) : ‖HolderMap.action hα a f‖ ≤ 2 * ‖a‖ * ‖f‖ := by
  apply HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    change ‖HolderMap.value a x (HolderMap.value f x)‖ ≤ _
    calc
      _ ≤ ‖HolderMap.value a x‖ * ‖HolderMap.value f x‖ := (HolderMap.value a x).le_opNorm _
      _ ≤ ‖a‖ * ‖f‖ := mul_le_mul (HolderMap.norm_value_le a x) (HolderMap.norm_value_le f x)
        (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg f, mul_nonneg (norm_nonneg a) (norm_nonneg f)]
  · exact HolderMap.action_holder a f

def actionLinear (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) :
    HolderMap X F α →ₗ[ℝ] HolderMap X G α where
  toFun := HolderMap.action hα a
  map_add' f g := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change HolderMap.value a x (HolderMap.value f x + HolderMap.value g x) = HolderMap.value a x (HolderMap.value f x) + HolderMap.value a x (HolderMap.value g x)
    exact map_add _ _ _
  map_smul' c f := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change HolderMap.value a x (c • HolderMap.value f x) = c • HolderMap.value a x (HolderMap.value f x)
    exact map_smul _ _ _

/-- Hölder operator fields act boundedly on Hölder functions. -/
def actionCLM (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) :
    HolderMap X F α →L[ℝ] HolderMap X G α :=
  (HolderMap.actionLinear hα a).mkContinuous (2 * ‖a‖) (HolderMap.norm_action_le hα a)

@[simp] theorem value_actionCLM (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) (x : X) : HolderMap.value (HolderMap.actionCLM hα a f) x = HolderMap.value a x (HolderMap.value f x) := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Bilinear
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}

local instance bilinearOperatorNormedGroup : NormedAddCommGroup (G →L[ℝ] H) := inferInstance
local instance bilinearOperatorNormedSpace : NormedSpace ℝ (G →L[ℝ] H) := inferInstance

def bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) : HolderMap X H α :=
  HolderMap.action hα (HolderMap.map L f) g

@[simp] theorem value_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) (x : X) :
    HolderMap.value (HolderMap.bilinear hα L f g) x = L (HolderMap.value f x) (HolderMap.value g x) := rfl

theorem norm_bilinear_le (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) :
    ‖HolderMap.bilinear hα L f g‖ ≤ (2 * ‖L‖) * ‖f‖ * ‖g‖ := by
  calc
    _ ≤ 2 * ‖HolderMap.map L f‖ * ‖g‖ := HolderMap.norm_action_le hα _ _
    _ ≤ 2 * (‖L‖ * ‖f‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (HolderMap.norm_map_le L f) (by norm_num))
        (norm_nonneg g)
    _ = _ := by ring

def bilinearLinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    HolderMap X F α →ₗ[ℝ] HolderMap X G α →ₗ[ℝ] HolderMap X H α where
  toFun f := HolderMap.actionLinear hα (HolderMap.map L f)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change L (HolderMap.value f x + HolderMap.value g x) (HolderMap.value h x) =
      L (HolderMap.value f x) (HolderMap.value h x) + L (HolderMap.value g x) (HolderMap.value h x)
    rw [map_add]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change L (c • HolderMap.value f x) (HolderMap.value h x) = c • L (HolderMap.value f x) (HolderMap.value h x)
    rw [map_smul]
    rfl

def bilinearCLM (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    HolderMap X F α →L[ℝ] HolderMap X G α →L[ℝ] HolderMap X H α :=
  (HolderMap.bilinearLinear hα L).mkContinuous₂ (2 * ‖L‖) (HolderMap.norm_bilinear_le hα L)

@[simp] theorem value_bilinearCLM (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) (x : X) :
    HolderMap.value (HolderMap.bilinearCLM hα L f g) x = L (HolderMap.value f x) (HolderMap.value g x) := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Polynomial
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

def constant (c : F) : HolderMap X F α := by
  refine ⟨(BoundedContinuousFunction.const X c, 0), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • (0 : F) = c - c
  simp

@[simp] theorem value_constant (c : F) (x : X) :
    HolderMap.value (HolderMap.constant (α := α) c) x = c := rfl

@[simp] theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → HolderMap X F α) (x : X) :
    HolderMap.value (∑ i ∈ s, f i) x = ∑ i ∈ s, HolderMap.value (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, HolderMap.value_add, BoundedContinuousFunction.add_apply, ih,
      Finset.sum_insert hi]

section ComplexProducts

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def listProduct (hα : 0 ≤ α) (l : List ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  l.foldr (fun i g ↦ HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) (f i) g) (HolderMap.constant 1)

@[simp] theorem value_listProduct (hα : 0 ≤ α) (l : List ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.listProduct hα l f) x = (l.map (fun i ↦ HolderMap.value (f i) x)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change HolderMap.value (f i) x * HolderMap.value (HolderMap.listProduct hα l f) x = _
    rw [ih]
    rfl

/-- The pointwise finite product, retaining the Hölder Banach topology. -/
def finiteProduct (hα : 0 ≤ α) (s : Finset ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  HolderMap.listProduct hα s.toList f

@[simp] theorem value_finiteProduct (hα : 0 ≤ α) (s : Finset ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.finiteProduct hα s f) x = ∏ i ∈ s, HolderMap.value (f i) x := by
  rw [HolderMap.finiteProduct, HolderMap.value_listProduct, Finset.prod_map_toList]

end ComplexProducts
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Moore
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.LinearAlgebra.Moore

def quaternionEntryCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Quaternion ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (show (Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] Quaternion ℝ) from
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }).continuous_of_finiteDimensional

def skewEntryCLM (n : ℕ) (i j : Fin n × Fin 2) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℂ :=
  (OAI.LinearAlgebra.Moore.skewQuaternionEntryCLM i.2 j.2).comp (quaternionEntryCLM n i.1 j.1)

variable {X : Type*} [MetricSpace X] {α : ℝ}

/-- The exact Pfaffian formula of the source, evaluated in the Hölder space. -/
def pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℂ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))
    (∑ σ : Equiv.Perm (Fin n × Fin 2),
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.finiteProduct hα Finset.univ (fun i : Fin n ↦
          OAI.Analysis.Normed.Function.Holder.HolderMap.map (skewEntryCLM n (σ (i, 0)) (σ (i, 1))) A)))

@[simp] theorem value_pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (pfaffianField hα n A) x = OAI.LinearAlgebra.Moore.pfaffian n (OAI.LinearAlgebra.Moore.skewComplexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) := by
  simp only [pfaffianField, OAI.Analysis.Normed.Function.Holder.HolderMap.value_map, OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum,
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct, ContinuousLinearMap.mul_apply', OAI.LinearAlgebra.Moore.pfaffian]
  rfl

/-- The actual signed Moore determinant as a smooth map of Hölder fields. -/
def mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map Complex.reCLM (pfaffianField hα n A)

@[simp] theorem value_mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDetField hα n A) x = OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) := by
  rw [mooreDetField, OAI.Analysis.Normed.Function.Holder.HolderMap.value_map, value_pfaffianField]
  rfl

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_MooreDerivative
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix.Norms.Elementwise ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.LinearAlgebra.Moore

variable {X : Type*} [MetricSpace X] {α : ℝ}

def fieldEvaluation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : X) :
    HolderMap X F α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM

@[simp] theorem fieldEvaluation_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : X) (f : HolderMap X F α) : fieldEvaluation x f = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x := rfl

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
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

local instance operatorFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance operatorFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance operatorSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance operatorSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance coefficientNormedGroup :
    NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
local instance coefficientNormedSpace :
    NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance

/-- The Hessian projection retains its full Hölder norm. -/
def hessianCLM : C2Holder (F := F) hΩK α →L[ℝ] HolderMap K (E →L[ℝ] E →L[ℝ] F) α where
  toFun f := f.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.snd.comp continuous_subtype_val

/-- A second-order operator with Cα coefficients acts boundedly from C²,α to Cα. -/
def secondOrderCLM (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α) :
    C2Holder (F := F) hΩK α →L[ℝ] HolderMap K G α :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.actionCLM hα a).comp C2Holder.hessianCLM

@[simp] theorem secondOrderCLM_apply (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : C2Holder (F := F) hΩK α) (x : K) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C2Holder.secondOrderCLM hα a f) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (C2Holder.secondDerivative f x) := rfl

end OAI.Analysis.Normed.Function.Holder.C2Holder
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

def secondJetToRealMatrixLinear {m s : ℕ} :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →ₗ[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toFun D := fun i j ↦ D (coordinateVector i) (coordinateVector j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def secondJetToRealMatrixCLM {m s : ℕ} :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toLinearMap := secondJetToRealMatrixLinear
  cont := by
    change Continuous (fun D : CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ ↦
      fun i j ↦ D (coordinateVector i) (coordinateVector j))
    fun_prop

def secondJetToQuaternionCLM {m s : ℕ} (e : Fin s → Q) :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m) (Fin m) Q :=
  (hessianMatrixCLM e).comp secondJetToRealMatrixCLM

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Polarization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section

section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

def cubicContraction (T : ι → ι → ι → ℝ) (C : ι → ι → ι → W) : W :=
  ∑ i, ∑ j, ∑ k, T i j k • C i j k

end Contraction
end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cubic symbol cancellation implies cancellation against symmetric third tensors. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

def coefficientTrilinear (C : ι → ι → ι → W) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] W :=
  ∑ i, ∑ j, ∑ k, (LinearMap.proj i).smulRight
    ((LinearMap.proj j).smulRight ((LinearMap.proj k).smulRight (C i j k)))

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The algebraic principal symbol of divergence of a Hessian cofactor. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

def hessianLinearMap (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := hessianMap e
  map_add' := hessianMap_add e
  map_smul' c A := hessianMap_smul e A c

def hessianSymbolComponent (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (p : m × s) (b : m) : Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Q where
  toFun H := star (e p.2) * D (hessianMap e H) p.1 b
  map_add' H K := by simp [hessianMap_add, map_add, mul_add]
  map_smul' c H := by simp [hessianMap_smul, map_smul]

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_DirectionalHessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hessian conservation along arbitrary fixed real directions. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

def directionalRealHessian (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix (m × s) (m × s) ℝ :=
  fun p q => fderiv ℝ (fderiv ℝ f) x (d p) (d q)

def directionalHessian (e : s → Q) (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix m m Q := hessianMap e (directionalRealHessian d f x)

def directionalThirdTensor (d : m × s → E) (f : E → ℝ) (x : E)
    (p : m × s) : Matrix (m × s) (m × s) ℝ :=
  fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)

def hessianCLM (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (hessianLinearMap e).toContinuousLinearMap

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Divergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- The real divergence-form coefficients of the actual Moore determinant.
They are polynomial in the quaternionic Hessian, with no inverse or
ellipticity hypothesis in their definition. -/
def mooreRealMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n A)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

local instance coefficientFirstNormedGroup : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientFirstNormedSpace : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientSecondNormedGroup : NormedAddCommGroup
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientSecondNormedSpace : NormedSpace ℝ
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Algebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebra of the wave current in `sections/current.tex`.

The complex field here represents the commutative quaternionic plane
`span(1, k)`. The order of quaternionic amplitudes is retained separately
in the outer-product lemmas.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open scoped Matrix

noncomputable section

abbrev Index (d : ℕ) := Option (Option (Fin d))

/-- The row `ℓ(w) = (-w·w/2, w, 1)`, indexed by time, space, and null time. -/
def phaseRow {d : ℕ} (w : Fin d → ℂ) : Index d → ℂ
  | none => -(∑ i, w i * w i) / 2
  | some none => 1
  | some (some i) => w i

/-- The tangent vector `Vᵛ = (1, (v+W)/2, -W·v/2)`. -/
def tangentVector {d : ℕ} (v W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => -(∑ i, W i * v i) / 2
  | some (some i) => (v i + W i) / 2

/-- The copy of the complex numbers spanned by `1` and the quaternionic `k`. -/
def complexK : ℂ →+* Quaternion ℝ where
  toFun z := ⟨z.re, 0, 0, z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

/-- The quaternionic unit perpendicular to the complex `k` plane. -/
def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- Exact quaternionic current column, preserving amplitude order. -/
def currentColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ)
    (amplitude : ι → Quaternion ℝ) : Index d → Quaternion ℝ :=
  fun a => ∑ j, complexK (tangentVector (v j) W a) * star (amplitude j)

/-- `A⁰ = χ χ*` from the manuscript. -/
def currentMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.outer (currentColumn W v amplitude)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Holomorphic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The holomorphic background `Φ` used to define the wave current.
This file proves its differential along every complex direction. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

/-- The holomorphic background `S₁ + (P·P)/(2Y)`. -/
def phi {d : ℕ} (z : Index d → ℂ) : ℂ :=
  z (some none) + (∑ i, z (some (some i)) * z (some (some i))) / (2 * z none)

/-- `W = P/Y` in the imaginary coordinates of the manuscript. -/
def ratio {d : ℕ} (z : Index d → ℂ) : Fin d → ℂ :=
  fun i => z (some (some i)) / z none

theorem phi_differential_algebra {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    h (some none) +
      ((∑ i : Fin d, (h (some (some i)) * z (some (some i)) +
        z (some (some i)) * h (some (some i)))) * (2 * z none) -
        (∑ i : Fin d, z (some (some i)) * z (some (some i))) * (2 * h none)) /
        (2 * z none) ^ 2 =
      ∑ a, phaseRow (ratio z) a * h a := by
  have hs : (∑ i : Fin d, (z (some (some i)) / z none) *
      (z (some (some i)) / z none)) =
      (∑ i : Fin d, z (some (some i)) * z (some (some i))) / (z none * z none) := by
    simp_rw [div_mul_div_comm]
    rw [Finset.sum_div]
  have hl : (∑ i : Fin d, (z (some (some i)) / z none) * h (some (some i))) =
      (∑ i : Fin d, z (some (some i)) * h (some (some i))) / z none := by
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]
  simp only [Fintype.sum_option, phaseRow, ratio, one_mul]
  rw [hs, hl]
  rw [Finset.sum_add_distrib]
  simp_rw [show ∀ i, h (some (some i)) * z (some (some i)) =
    z (some (some i)) * h (some (some i)) from fun _ => mul_comm _ _]
  field_simp
  ring

/-- Equation (Phi-derivative): the differential is exactly the phase row `ℓ(W)`.
The direction is arbitrary and the only restriction is the stated domain `Y ≠ 0`. -/
theorem hasDerivAt_phi_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun q : ℂ => phi (fun a => z a + q * h a))
      (∑ a, phaseRow (ratio z) a * h a) 0 := by
  have hz (a : Index d) :
      HasDerivAt (fun q : ℂ => z a + q * h a) (h a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hz (some (some i))).mul (hz (some (some i))))
  have hy := (hz none).const_mul (2 : ℂ)
  have hden : 2 * (z none + (0 : ℂ) * h none) ≠ 0 := by
    simpa using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY
  have hh := (hz (some none)).add (hp.div hy hden)
  refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [phi]
  · simpa only [Pi.mul_apply, zero_mul, add_zero] using
      (phi_differential_algebra z h hY).symm

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Divergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differential ingredients for the wave-current divergence calculation.
The Gaussian pair is defined by its actual scalar expression. The calculus
lemmas take ordinary derivative certificates for input curves; they do not
assume the weighted conservation identity to be proved.
-/

namespace OAI.Analysis.Calculus.Current

noncomputable section

def squaredDistance {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ‖W i - (v i : ℂ)‖ ^ 2

def gaussianLog {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : ℝ :=
  -(d : ℝ) * Real.log y -
    y / 2 * (κ * squaredDistance W v + κ' * squaredDistance W v')

/-- The pair weight `N` of equation (current-gaussian-pair), on `y > 0`. -/
def gaussianPair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : ℝ := Real.exp (gaussianLog κ κ' v v' y W)

/-- A real line in the actual complex imaginary-coordinate space. -/
def imaginaryLine {d : ℕ} (z h : Index d → ℂ) (t : ℝ) : Index d → ℂ :=
  fun a => z a + (t : ℂ) * h a

@[simp] theorem imaginaryLine_zero {d : ℕ} (z h : Index d → ℂ) :
    imaginaryLine z h 0 = z := by
  funext a
  simp [imaginaryLine]

def radiusSlope {d : ℕ} (z h : Index d → ℂ) : ℝ :=
  inner ℝ (z none) (h none) / ‖z none‖

def ratioSlope {d : ℕ} (z h : Index d → ℂ) : Fin d → ℂ :=
  fun i => (h (some (some i)) * z none - z (some (some i)) * h none) / z none ^ 2

/-- The actual scalar field `N` on the imaginary coordinates. -/
def gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  gaussianPair κ κ' v v' ‖z none‖ (ratio z)

/-- Explicit directional derivative of `log N` in the actual imaginary coordinates. -/
def gaussianLogSlope {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) : ℝ :=
  -(d : ℝ) * (radiusSlope z h / ‖z none‖) -
    ((radiusSlope z h / 2) *
      (κ * squaredDistance (ratio z) v + κ' * squaredDistance (ratio z) v') +
      ‖z none‖ / 2 *
        (κ * (∑ i, 2 * inner ℝ (ratio z i - (v i : ℂ)) (ratioSlope z h i)) +
         κ' * (∑ i, 2 * inner ℝ (ratio z i - (v' i : ℂ)) (ratioSlope z h i))))

/-- The two real directional derivatives that form `∑ conj(Vₐ) barDₐ`.
The equivalence with the coordinate sum is real linearity of the differential. -/
def barDirectional {d : ℕ} (f : (Index d → ℂ) → ℝ) (z V : Index d → ℂ) : ℂ :=
  ((deriv (fun t => f (imaginaryLine z V t)) 0 : ℝ) : ℂ) +
    Complex.I * ((deriv (fun t => f (imaginaryLine z (fun a => Complex.I * V a) t)) 0 : ℝ) : ℂ)

def distanceSlope {d : ℕ} (W h : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, 2 * inner ℝ (W i - (v i : ℂ)) (h i)

def energySlope {d : ℕ} (y : ℝ) (W : Fin d → ℂ) (y' : ℝ)
    (W' : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  y' * squaredDistance W v + y * distanceSlope W W' v

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Wirtinger
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate Wirtinger operators and their relation to real directional derivatives. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

def complexBarDirectional {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) : ℂ :=
  deriv (fun t : ℝ => f (imaginaryLine z V t)) 0 +
    Complex.I * deriv (fun t : ℝ => f (imaginaryLine z (fun a => Complex.I * V a) t)) 0

/-- `∂p + i∂q`, which is twice the antiholomorphic Wirtinger derivative. -/
def barD {d : ℕ} (f : (Index d → ℂ) → ℂ) (z : Index d → ℂ) (a : Index d) : ℂ :=
  deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a 1) t)) 0 +
    Complex.I * deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a Complex.I) t)) 0

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Coefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual coordinate derivatives of the current's holomorphic coefficient vector. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

def tangentField {d : ℕ} (v : Fin d → ℝ) (z : Index d → ℂ) : Index d → ℂ :=
  tangentVector (fun i => (v i : ℂ)) (ratio z)

def tangentSelfSlope {d : ℕ} (z : Index d → ℂ) (c : ℂ) : Index d → ℂ
  | none => 0
  | some none => 0
  | some (some _) => c / (2 * z none)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_MovingFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def tangentSlope {d : ℕ} (v : Fin d → ℝ) (z h : Index d → ℂ) : Index d → ℂ
  | none => 0
  | some none => -(∑ i, ratioSlope z h i * (v i : ℂ)) / 2
  | some (some i) => ratioSlope z h i / 2

def movingUnit {d : ℕ} (z : Index d → ℂ) : ℂ := z none / (‖z none‖ : ℂ)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Pairs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (a b : Index d) : ℂ :=
  (tangentField v z a * star (tangentField v' z b) +
    tangentField v' z a * star (tangentField v z b)) * (gaussianField κ κ' v v' z : ℂ)

def pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (a b : Index d) : ℂ :=
  (tangentField v z a * tangentField v' z b -
    tangentField v' z a * tangentField v z b) *
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z

def crossPhase {d : ℕ} (κ' : ℝ) (v' : Fin d → ℝ) (V : Index d → ℂ) : ℂ :=
  (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def realPhaseRow {d : ℕ} (v : Fin d → ℝ) : Index d → ℝ
  | none => -(∑ i, v i * v i) / 2
  | some none => 1
  | some (some i) => v i

def phaseDifference {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) (a : Index d) : ℝ :=
  κ' * realPhaseRow v' a - κ * realPhaseRow v a

def phaseArgument {d : ℕ} (L x : Index d → ℝ) : ℝ := ∑ a, L a * x a

def realLine {d : ℕ} (x : Index d → ℝ) (a : Index d) (t : ℝ) : Index d → ℝ :=
  fun b => x b + t * (Pi.single a 1 : Index d → ℝ) b

@[simp] theorem realLine_zero {d : ℕ} (x : Index d → ℝ) (a : Index d) :
    realLine x a 0 = x := by ext b; simp [realLine]

def phaseF {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
  cR * Real.cos (phaseArgument L x) - cI * Real.sin (phaseArgument L x)

def phaseG {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
  cR * Real.sin (phaseArgument L x) + cI * Real.cos (phaseArgument L x)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_WaveDivergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The paired divergence equations for the actual oscillatory current fields. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

def realD {d : ℕ} (f : (Index d → ℝ) → ℂ) (x : Index d → ℝ) (a : Index d) : ℂ :=
  deriv (fun t : ℝ => f (realLine x a t)) 0

def wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : ℂ :=
  pairedC κ κ' v v' z a b * (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ)

def wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : ℂ :=
  pairedE κ κ' v v' z a b * (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Quaternion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def quaternionPair (C E : ℂ) : Quaternion ℝ := complexK C + complexK E * qi

def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩

def quaternionRealD {d : ℕ} (F : (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a : Index d) : Quaternion ℝ :=
  deriv (fun t : ℝ => F (realLine x a t) z) 0

def quaternionImagD {d : ℕ} (F : (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a : Index d) (c : ℂ) : Quaternion ℝ :=
  deriv (fun t : ℝ => F x (imaginaryLine z (Pi.single a c) t)) 0

/-- The three-real-slot Fueter divergence for a quaternion-valued column. -/
def quaternionDivergence {d : ℕ}
    (F : Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  ∑ a, (quaternionRealD (F a) x z a - qi * quaternionImagD (F a) x z a 1 -
    qj * quaternionImagD (F a) x z a Complex.I)

def wavePairedQuaternion {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : Quaternion ℝ :=
  quaternionPair (wavePairedC κ κ' cR cI v v' x z a b)
    (wavePairedE κ κ' cR cI v v' x z a b)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Amplitudes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def movingEmbed (e c : ℂ) : Quaternion ℝ :=
  (c.re : Quaternion ℝ) + (complexK e * qi) * (c.im : Quaternion ℝ)

def modeCovector {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (a : Index d) : ℝ :=
  κ * realPhaseRow v a

def phaseComplex {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℂ :=
  ⟨phaseF cR cI L x, phaseG cR cI L x⟩

def crossReal (cR cI dR dI : ℝ) : ℝ := cR * dR + cI * dI
def crossImag (cR cI dR dI : ℝ) : ℝ := cR * dI - cI * dR

def modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  Real.exp (-(d : ℝ) / 2 * Real.log ‖z none‖ -
    κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)

/-- A single mode amplitude, with the constant frequency normalization absorbed
into `cR,cI`. `normalizedModeAmplitude` below restores it explicitly. -/
def modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  movingEmbed (movingUnit z)
    ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Expansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def modeCurrentTerm {d : ℕ} (κ κ' cR cI dR dI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : Quaternion ℝ :=
  complexK (tangentField v z a) *
    (star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z) *
      star (complexK (tangentField v' z b))

def modeCurrent {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  currentMatrix (ratio z) (fun j i => (v j i : ℂ))
    (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) x z)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Wave
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Topology Matrix

def frequencyNormalization (d : ℕ) (κ : ℝ) : ℝ := κ ^ ((d : ℝ) / 2)

def normalizedModeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  modeAmplitude κ (frequencyNormalization d κ * cR) (frequencyNormalization d κ * cI) v x z

def waveCurrent {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  currentMatrix (ratio z) (fun j i => (v j i : ℂ))
    (fun j => normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

def realQCLM : ℝ →L[ℝ] Quaternion ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight 1

def complexKCLM : ℂ →L[ℝ] Quaternion ℝ :=
  Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight (complexK Complex.I)

def quaternionReCLM : Quaternion ℝ →L[ℝ] ℝ :=
  { QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1) with cont := Quaternion.continuous_re }

theorem contDiffAt_ratio {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (i : Fin d) :
    ContDiffAt ℝ ⊤ (fun w => ratio w i) z := by
  unfold ratio
  simp only [div_eq_mul_inv]
  fun_prop (disch := assumption)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Strong
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

/-- The actual coordinate-derivative array in the three-slot convention
`(real, i, j)` used by the quaternionic calculus section. -/
def threeSlotMatrixDerivative {d : ℕ}
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ))
    (x : Index d → ℝ) (z : Index d → ℂ)
    (p : Index d × Fin 3) : Matrix (Index d) (Index d) (Quaternion ℝ) := fun r s =>
  ![quaternionRealD (fun q w => A q w r s) x z p.1,
    quaternionImagD (fun q w => A q w r s) x z p.1 1,
    quaternionImagD (fun q w => A q w r s) x z p.1 Complex.I] p.2

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The current's separate real/imaginary derivatives as genuine joint derivatives. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Matrix Matrix.Norms.Elementwise

abbrev CurrentSpace (d : ℕ) := (Index d → ℝ) × (Index d → ℂ)

def currentDirection {d : ℕ} (p : Index d × Fin 3) : CurrentSpace d :=
  ![(Pi.single p.1 1, 0), (0, Pi.single p.1 1), (0, Pi.single p.1 Complex.I)] p.2

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The holomorphic coordinates and defining function of the periodic fibers.
The fixed-time coordinate here is `T = Y - S₁ = √2 τ`, so that no choice of
square-root normalization enters the inversion argument. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

def fiberQuadratic {d : ℕ} (W : Fin d → ℂ) : ℂ := ∑ i, W i * W i

def fiberDenominator {d : ℕ} (W : Fin d → ℂ) : ℂ := 1 + fiberQuadratic W / 2

def fiberInverse {d : ℕ} (T : ℂ) (W : Fin d → ℂ) (F : ℂ) : Index d → ℂ
  | none => (T + F) / fiberDenominator W
  | some none => (T + F) / fiberDenominator W - T
  | some (some i) => W i * ((T + F) / fiberDenominator W)

theorem norm_fiberQuadratic_le {d : ℕ} (W : Fin d → ℂ) :
    ‖fiberQuadratic W‖ ≤ ∑ i, ‖W i‖ ^ 2 := by
  calc
    ‖fiberQuadratic W‖ ≤ ∑ i, ‖W i * W i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, pow_two]

theorem fiberDenominator_ne_zero {d : ℕ} (W : Fin d → ℂ)
    (hW : (∑ i, ‖W i‖ ^ 2) < 2) : fiberDenominator W ≠ 0 := by
  have hb := norm_fiberQuadratic_le W
  have hsmall : ‖fiberQuadratic W / 2‖ < 1 := by
    rw [norm_div]
    norm_num
    linarith
  intro h
  have heq : fiberQuadratic W / 2 = -1 := by
    have := h
    unfold fiberDenominator at this
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using this)
  rw [heq] at hsmall
  norm_num at hsmall

theorem ratio_fiberInverse {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    ratio (fiberInverse T W F) = W := by
  funext i
  simp [ratio, fiberInverse, div_ne_zero hN hD]

theorem fiberInverse_phi_algebra (T F q : ℂ)
    (_ : T + F ≠ 0) (hD : 1 + q / 2 ≠ 0) :
    (T + F) / (1 + q / 2) - T +
      q * ((T + F) / (1 + q / 2)) ^ 2 / (2 * ((T + F) / (1 + q / 2))) = F := by
  have h2 : 2 + q ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h2]
  ring

theorem phi_fiberInverse {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    phi (fiberInverse T W F) = F := by
  have hs (Y : ℂ) : (∑ i, (W i * Y) * (W i * Y)) = fiberQuadratic W * Y ^ 2 := by
    simp only [fiberQuadratic, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [phi, fiberInverse]
  rw [hs]
  exact fiberInverse_phi_algebra T F (fiberQuadratic W) hN hD

/-- The holomorphic map whose squared norm defines the fiber. -/
def fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => 10 * phi z / (a : ℂ)
  | some i => ratio z i / (w : ℂ)

def fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
  (∑ i, ‖fiberMap w a z i‖ ^ 2) - 1

theorem fiberDefining_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberDefining w a z =
      (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 + 100 * ‖phi z‖ ^ 2 / a ^ 2 - 1 := by
  simp only [fiberDefining, Fintype.sum_option, fiberMap, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  norm_num
  rw [← Finset.sum_div]
  ring

theorem contDiffAt_phi_real {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (phi : (Index d → ℂ) → ℂ) z := by
  unfold phi
  simp only [div_eq_mul_inv]
  fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)

theorem contDiffAt_fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    ContDiffAt ℝ ⊤ (fun q => fiberMap w a q i) z := by
  cases i with
  | none => exact (contDiffAt_const.mul (contDiffAt_phi_real z hY)).div_const _
  | some i => exact (contDiffAt_ratio z hY i).div_const _

theorem contDiffAt_fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberDefining w a) z := by
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_fiberMap w a z hY i).norm_sq ℂ

theorem fiber_ratio_bound {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : 0 < w) (hr : fiberDefining w a z ≤ 0) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ w ^ 2 := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  have hb : (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 ≤ 1 := by linarith
  exact (div_le_one (sq_pos_of_pos hw)).mp hb

theorem fiberDenominator_ne_zero_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : fiberDenominator (ratio z) ≠ 0 := by
  apply fiberDenominator_ne_zero
  have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  linarith

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

/-- The exact Jacobian row of `P_i / Y`. -/
def ratioRow {d : ℕ} (z : Index d → ℂ) (i : Fin d) : Index d → ℂ
  | none => -ratio z i / z none
  | some none => 0
  | some (some j) => if j = i then 1 / z none else 0

theorem ratioRow_apply {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) (i : Fin d) :
    (∑ b, ratioRow z i b * h b) = ratioSlope z h i := by
  simp [Fintype.sum_option, ratioRow, ratioSlope, ratio]
  field_simp
  ring

def fiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Index d) ℂ
  | none, b => (10 / (a : ℂ)) * phaseRow (ratio z) b
  | some i, b => (1 / (w : ℂ)) * ratioRow z i b

theorem hasDerivAt_ratio_complexLine {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    HasDerivAt (fun t : ℂ => ratio (fun b => z b + t * h b) i) (ratioSlope z h i) 0 := by
  have hz (b : Index d) : HasDerivAt (fun t : ℂ => z b + t * h b) (h b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h b)).const_add (z b)
  simpa [ratio, ratioSlope] using (hz (some (some i))).fun_div (hz none) (by simpa using hY)

/-- Each row really differentiates the stated holomorphic fiber map. -/
theorem hasDerivAt_fiberMap_complexLine {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    HasDerivAt (fun t : ℂ => fiberMap w a (fun b => z b + t * h b) i)
      ((fiberJacobian w a z *ᵥ h) i) 0 := by
  cases i with
  | none =>
    refine (((hasDerivAt_phi_line z h hY).const_mul (10 : ℂ)).div_const (a : ℂ)).congr_deriv (Eq.symm ?_)
    · simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum]
      ring
  | some i =>
    refine ((hasDerivAt_ratio_complexLine z h hY i).div_const (w : ℂ)).congr_deriv (Eq.symm ?_)
    · simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum]
      rw [ratioRow_apply z h hY i]
      ring

/-- The unique free direction of the full fiber Jacobian, normalized by `dY = 1`. -/
def fiberKernelVector {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => 1
  | some none => -fiberQuadratic (ratio z) / 2
  | some (some i) => ratio z i

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Holomorphic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section
open scoped Topology

/-- The three slots project to `0, 1, i` in the imaginary complex coordinates. -/
def imaginarySlot : Fin 3 → ℂ := ![0, 1, Complex.I]

def imaginaryDirection {ι : Type*} [DecidableEq ι] (a : ι) (α : Fin 3) : ι → ℂ :=
  imaginarySlot α • Pi.single a 1

/-- The actual three-slot Hessian of a function independent of real coordinates.
The zero projected direction records that its real-coordinate derivatives vanish. -/
def imaginaryHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : Matrix ι ι Q :=
  hessianMap threeSlots (fun p q =>
    (fderiv ℝ (fderiv ℝ u) z (imaginaryDirection p.1 p.2)) (imaginaryDirection q.1 q.2))

def imaginaryGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : ι → Q :=
  fun a => ∑ α : Fin 3, (fderiv ℝ u z (imaginaryDirection a α)) • threeSlots α

end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem contDiffAt_fiberMap_complex {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    ContDiffAt ℂ 2 (fun q => fiberMap w a q i) z := by
  cases i <;> unfold fiberMap phi ratio <;>
    fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)

theorem fderiv_fiberMap {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    fderiv ℂ (fun q => fiberMap w a q i) z h = (fiberJacobian w a z *ᵥ h) i := by
  have hf := (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℂ => fun b => z b + t * h b) h 0 := by
    have e : (fun t : ℂ => fun b => z b + t * h b) = fun t : ℂ => z + id t • h := by
      funext t b
      simp
    rw [e]
    exact (((hasDerivAt_id (0 : ℂ)).smul_const h).const_add z).congr_deriv (by simp)
  have hf' : HasFDerivAt (fun q => fiberMap w a q i)
      (fderiv ℂ (fun q => fiberMap w a q i) z) (fun b => z b + (0 : ℂ) * h b) := by
    simpa only [zero_mul, add_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 hl
  exact hh.unique (hasDerivAt_fiberMap_complexLine w a z h hY i)

def quaternionFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Index d) (Quaternion ℝ) :=
  fun i b => complexK (fiberJacobian w a z i b)

def fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fiberDefining w a) z

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Quaternion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

def quaternionFirst : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.re, q.imK⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def quaternionSecond : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.imI, q.imJ⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Normal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

def fiberGradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Index d → Quaternion ℝ :=
  OAI.Analysis.Calculus.Quaternion.imaginaryGradient (fiberDefining w a) z

def backgroundHessian {d : ℕ} (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun q => ‖phi q‖ ^ 2) z

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact cutoff factor in the regularized wave current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise ContDiff

def cutoffCurrent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  g (phi z / (a : ℂ)) • A x z

/-- A concrete smooth cutoff with the exact inner and outer radii in the source. -/
def phaseBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 100
  rOut := 1 / 20
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def phaseCutoff : ℂ → ℝ := phaseBump

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_IndexedCofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore cofactor on an arbitrary finite coordinate index set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι]

def matrixToFin (A : Matrix ι ι Q) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
  fun i j => A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)

def matrixFromFin (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) : Matrix ι ι Q :=
  fun i j => A (Fintype.equivFin ι i) (Fintype.equivFin ι j)

def vectorToFin (v : ι → Q) : Fin (Fintype.card ι) → Q :=
  fun i => v ((Fintype.equivFin ι).symm i)

def vectorFromFin (v : Fin (Fintype.card ι) → Q) : ι → Q :=
  fun i => v (Fintype.equivFin ι i)

def matrixToFinCLM : Matrix ι ι Q →L[ℝ]
    Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
  ({ toFun := matrixToFin
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix ι ι Q →ₗ[ℝ] _).toContinuousLinearMap

def matrixFromFinCLM : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q →L[ℝ]
    Matrix ι ι Q :=
  ({ toFun := matrixFromFin
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : _ →ₗ[ℝ] Matrix ι ι Q).toContinuousLinearMap

def indexedMooreDet (A : Matrix ι ι Q) : ℝ := OAI.LinearAlgebra.Moore.mooreDet (Fintype.card ι) (matrixToFin A)

def indexedCofactor (A : Matrix ι ι Q) : Matrix ι ι Q :=
  matrixFromFin (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι) (matrixToFin A))

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The genuine Moore-cofactor regularizer of the fiber defining function. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

def fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) := OAI.Analysis.Calculus.Quaternion.indexedCofactor (fiberHessian w a z)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Time
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict positivity in the manuscript's physical-time direction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

/-- The time coordinate is `(Y-S)/√2`, so this is precisely the rotated TT entry. -/
def fiberTimeComponent {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
  ((fiberCofactor w a z none none - fiberCofactor w a z none (some none) -
    fiberCofactor w a z (some none) none +
    fiberCofactor w a z (some none) (some none)).re) / 2

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CurrentIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bochner averaging preserves the actual current's algebraic constraints. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

local instance instNormedAddCommGroupMatrixQ : NormedAddCommGroup (Matrix ι ι Q) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Q))

local instance instNormedSpaceRealMatrixQ : NormedSpace ℝ (Matrix ι ι Q) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Q))

local instance instContinuousSMulRealMatrixQ : ContinuousSMul ℝ (Matrix ι ι Q) :=
  inferInstanceAs (ContinuousSMul ℝ (ι → ι → Q))

local instance instContinuousENormMatrixQ : ContinuousENorm (Matrix ι ι Q) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Q))

def currentRowCLM (r v : ι → Q) : Matrix ι ι Q →L[ℝ] Q :=
  ({ toFun := fun A => r ⬝ᵥ (A *ᵥ v)
     map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] } :
    Matrix ι ι Q →ₗ[ℝ] Q).toContinuousLinearMap

def currentQuadraticCLM (v : ι → Q) : Matrix ι ι Q →L[ℝ] ℝ :=
  ({ toFun := fun A => (star v ⬝ᵥ (A *ᵥ v)).re
     map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] } :
    Matrix ι ι Q →ₗ[ℝ] ℝ).toContinuousLinearMap

def currentStarCLM : Matrix ι ι Q →L[ℝ] Matrix ι ι Q :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := by
       intro c A
       apply Matrix.ext
       intro i j
       simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
         RingHom.id_apply] } : Matrix ι ι Q →ₗ[ℝ] Matrix ι ι Q).toContinuousLinearMap

variable {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype σ]

def currentDivergenceCLM (e : σ → Q) (d : ι × σ → E) (b : ι) :
    (E →L[ℝ] Matrix ι ι Q) →L[ℝ] Q :=
  ({ toFun := fun L => strongDivergence e (fun p => L (d p)) b
     map_add' := by
       intros
       simp [strongDivergence, mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intros
       simp [strongDivergence, Finset.smul_sum] } :
    (E →L[ℝ] Matrix ι ι Q) →ₗ[ℝ] Q).toContinuousLinearMap

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Regularized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cutoff, spatially averaged, strictly positive regularized current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

variable {d : ℕ} {ι α : Type*} [Fintype ι] [MeasurableSpace α]

local instance instContinuousENormMatrixIndexQuaternionReal : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))

def averagedWaveCurrent (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  ∫ t, waveCurrent κ cR cI v (x + shift t) z ∂μ

def timeComponent (A : Matrix (Index d) (Index d) (Quaternion ℝ)) : ℝ :=
  (A none none - A none (some none) - A (some none) none + A (some none) (some none)).re / 2

def timeVector (d : ℕ) : Index d → Quaternion ℝ :=
  Pi.single none 1 - Pi.single (some none) 1

def regularizedCurrent (μ : Measure α) (shift : α → Index d → ℝ) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CompactAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiation of averages over a compact parameter space. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped Topology

variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] [CompleteSpace F] [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuous_section_of_continuousOn {O : Set E} (A : E → α → F)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ)) {x : E} (hx : x ∈ O) :
    Continuous (A x) := by
  rw [← continuousOn_univ]
  exact hA.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, Set.mem_univ _⟩)

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y) :
    HasFDerivAt (fun y => ∫ t, A y t ∂μ) (∫ t, fderiv ℝ (fun y => A y t) x ∂μ) x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hK : IsCompact (Metric.closedBall x ε ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall x ε).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hDf.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
  have hAc (y : E) (hy : y ∈ O) : Continuous (A y) :=
    continuous_section_of_continuousOn A hA hy
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hAi : Integrable (A x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hAc x hx).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ (fun z => A z t) y)
    (Metric.closedBall_mem_nhds x hε) ?_ hAi hDc.aestronglyMeasurable
      (bound := fun _ => C) ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hAc y hy).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t y hy => hC (y, t) ⟨hy, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun t y hy => (hD y (hsub hy) t).hasFDerivAt

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_AverageCompact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual averaging of the finite wave current over compact spatial translations. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {d : ℕ} {ι α : Type*} [Fintype ι]

def waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) :
    Matrix (Index d) (Index d) (Quaternion ℝ) := waveCurrent κ cR cI v q.1 q.2

def currentNonzeroDomain (d : ℕ) : Set (CurrentSpace d) := {q | q.2 none ≠ 0}

def shiftedWave (shift : α → Index d → ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (t : α) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  waveField κ cR cI v (q + (shift t, 0))

section Compact
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

local instance instContinuousENormMatrixIndexQuaternionReal_1 : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))

end Compact
end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_RegularizedDivergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Conservation of the actual compactly averaged, cut off, regularized current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

variable {d : ℕ} {ι α : Type*} [Fintype ι]

local instance instNormedAddCommGroupMatrixIndexQ : NormedAddCommGroup (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (NormedAddCommGroup (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))

local instance instNormedSpaceRealMatrixIndexQ : NormedSpace ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (NormedSpace ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized Japanese-bracket kernel used for spatial regularization. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory
open scoped ContDiff

abbrev SpatialSpace (d : ℕ) := EuclideanSpace ℝ (Option (Fin d))

def kernelProfile (d : ℕ) (x : SpatialSpace d) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(2 * ((d : ℝ) + 1) + 4) / 2)

def kernelConstant (d : ℕ) : ℝ := (∫ x, kernelProfile d x)⁻¹

/-- `C_n h⁻ⁿ ⟨x/h⟩⁻²ⁿ⁻⁴`, with `n=d+1`. -/
def smoothingKernel (d : ℕ) (h : ℝ) (x : SpatialSpace d) : ℝ :=
  kernelConstant d * (h ^ (d + 1))⁻¹ * kernelProfile d (h⁻¹ • x)

def sourceKernelMeasure (d : ℕ) (h : ℝ) : Measure (SpatialSpace d) :=
  volume.withDensity (fun x => ENNReal.ofReal (smoothingKernel d h x))

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodization of the source kernel on the fixed spatial torus of side 100.
The compact cube represents the torus measure; no pointwise summation of a
periodized density is needed for averaging smooth periodic fields. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

abbrev SpatialCube (d : ℕ) := Option (Fin d) → Set.Icc (0 : ℝ) 100

def wrapSpatial (d : ℕ) (x : SpatialSpace d) : SpatialCube d := fun i =>
  ⟨100 * Int.fract (x i / 100), by
    constructor
    · positivity
    · have hi := Int.fract_lt_one (x i / 100)
      linarith⟩

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_BoundaryDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Gaussian decay of the smoothed wave term on the lateral boundary. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

theorem fiber_ratio_coordinate_le_one {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) (i : Fin d) : ‖ratio z i‖ ≤ 1 := by
  have hs := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ratio z i)]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Flux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact cancellation of the cofactor's lateral normal flux. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

theorem fiberMap_coordinate_norm_le_one {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining w a z ≤ 0) (i : Option (Fin d)) : ‖fiberMap w a z i‖ ≤ 1 := by
  have hi : ‖fiberMap w a z i‖ ^ 2 ≤ ∑ j, ‖fiberMap w a z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖fiberMap w a z j‖) (Finset.mem_univ i)
  change (∑ j, ‖fiberMap w a z j‖ ^ 2) - 1 ≤ 0 at hr
  nlinarith [norm_nonneg (fiberMap w a z i)]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Height
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The lower height bound follows from the actual fiber and time inequalities. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

def imaginaryTime {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (z none - z (some none)) / (Real.sqrt 2 : ℂ)

theorem fiberDenominator_mul_height {d : ℕ} (z : Index d → ℂ) :
    fiberDenominator (ratio z) * z none = z none - z (some none) + phi z := by
  by_cases hY : z none = 0
  · simp [fiberDenominator, fiberQuadratic, ratio, phi, hY]
  · simp only [fiberDenominator, fiberQuadratic, ratio, phi]
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    field_simp
    ring

theorem fiber_phase_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : ‖phi z‖ ≤ a / 10 := by
  have hf := fiberMap_coordinate_norm_le_one (1 / 10) a z hr none
  have hf' : 10 * ‖phi z‖ / a ≤ 1 := by
    simpa [fiberMap, norm_div, norm_mul, abs_of_pos ha] using hf
  have := (div_le_iff₀ ha).mp hf'
  linarith

theorem fiberDenominator_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberDenominator (ratio z)‖ ≤ 201 / 200 := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖fiberQuadratic (ratio z) / 2‖ := norm_add_le _ _
    _ ≤ _ := by simp only [norm_one, norm_div] <;> norm_num <;> linarith

theorem fiber_time_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none - z (some none)‖ ≤ (201 / 200) * ‖z none‖ + a / 10 := by
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    rw [fiberDenominator_mul_height]
    ring
  rw [he]
  calc
    _ ≤ ‖fiberDenominator (ratio z) * z none‖ + ‖phi z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (fiberDenominator_norm_le a z hr)
        (norm_nonneg _)) (fiber_phase_norm_le a ha z hr)

theorem fiber_height_lower_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : (6 / 5) * a ≤ ‖z none - z (some none)‖) : a ≤ ‖z none‖ := by
  have hu := fiber_time_norm_le a ha z hr
  nlinarith [norm_nonneg (z none)]

/-- This discharges the height hypothesis used by the quantitative current
bounds from the paper's actual condition `a ≤ |τ|`. -/
theorem fiber_height_ge_scale {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : a ≤ ‖z none‖ := by
  apply fiber_height_lower_of_null_time a ha z hr
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs' : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht' : a ≤ ‖z none - z (some none)‖ / Real.sqrt 2 := by
    simpa [imaginaryTime, norm_div, abs_of_pos hs] using ht
  have hmul := (le_div_iff₀ hs).mp ht'
  nlinarith [mul_le_mul_of_nonneg_right hs' ha.le]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Coercivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniform lower bound for the spatial fiber Jacobian. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion Set Metric
open scoped Matrix Matrix.Norms.Elementwise

def admissibleRatios (d : ℕ) : Set (Fin d → ℂ) :=
  {W | (∑ i, ‖W i‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}

def modelFiberPoint {d : ℕ} (W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => 0
  | some (some i) => W i

def baseFiberJacobian {d : ℕ} (W : Fin d → ℂ) : Matrix (Option (Fin d)) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  quaternionFiberJacobian 1 10 (modelFiberPoint W)

def fiberSpatialLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q
  | none => v none
  | some none => v none
  | some (some i) => v (some i)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_TimeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Comparability of the null height with the physical imaginary time. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem fiberDenominator_norm_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    (199 / 200 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hd : ‖(1 : ℂ) - fiberDenominator (ratio z)‖ ≤ (1 / 200 : ℝ) := by
    have he : (1 : ℂ) - fiberDenominator (ratio z) = - (fiberQuadratic (ratio z) / 2) := by
      unfold fiberDenominator
      ring
    rw [he, norm_neg, norm_div]
    norm_num
    linarith
  have hn := norm_sub_norm_le (1 : ℂ) (fiberDenominator (ratio z))
  norm_num at hn
  linarith

theorem fiber_height_upper_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖z none - z (some none)‖) :
    ‖z none‖ ≤ 2 * ‖z none - z (some none)‖ := by
  have he := congrArg norm (fiberDenominator_mul_height z)
  rw [norm_mul] at he
  have hb := norm_add_le (z none - z (some none)) (phi z)
  rw [← he] at hb
  have hl := mul_le_mul_of_nonneg_right (fiberDenominator_norm_lower a z hr) (norm_nonneg (z none))
  have hf := fiber_phase_norm_le a ha z hr
  nlinarith [norm_nonneg (z none - z (some none))]

theorem imaginaryTime_norm {d : ℕ} (z : Index d → ℂ) :
    ‖z none - z (some none)‖ = ‖imaginaryTime z‖ * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [imaginaryTime, abs_of_nonneg (Real.sqrt_nonneg _), hs]

theorem fiber_height_le_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hs₁ : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hs₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have ht' : a ≤ ‖z none - z (some none)‖ := by
    rw [imaginaryTime_norm]
    exact ht.trans (le_mul_of_one_le_right (norm_nonneg _) hs₁)
  have hy := fiber_height_upper_of_null_time a ha z hr ht'
  rw [imaginaryTime_norm] at hy
  nlinarith [mul_le_mul_of_nonneg_left hs₂ (norm_nonneg (imaginaryTime z))]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Rescale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact row scaling from the compact model to the actual fiber Hessian. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

def fiberRowScale {d : ℕ} (a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (a : ℂ) / 10
  | some _ => z none / 10

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Ellipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform ellipticity on the true fibers, including the small-time scaling. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

def fiberSpatialForm {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : ℝ :=
  (star (fiberSpatialLift v) ⬝ᵥ
    (fiberHessian (1 / 10) a z *ᵥ fiberSpatialLift v)).re

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Transverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The pushforward of the radial field in the defining holomorphic coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

def radialHeight {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (phi z - z none * fiberQuadratic (ratio z)) / fiberDenominator (ratio z)

def fiberRadialField {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => radialHeight z
  | some none => radialHeight z
  | some (some i) => ratio z i * (z none + radialHeight z)

theorem ratioRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    ∑ b, ratioRow z i b * fiberRadialField z b = ratio z i := by
  simp [ratioRow, fiberRadialField, Fintype.sum_option]
  field_simp
  ring

theorem phaseRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hD : fiberDenominator (ratio z) ≠ 0) :
    ∑ b, phaseRow (ratio z) b * fiberRadialField z b = phi z := by
  simp only [Fintype.sum_option, phaseRow, fiberRadialField, one_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change -(fiberQuadratic (ratio z)) / 2 * radialHeight z +
    (radialHeight z + fiberQuadratic (ratio z) * (z none + radialHeight z)) = _
  unfold radialHeight
  have he : fiberDenominator (ratio z) = 1 + fiberQuadratic (ratio z) / 2 := rfl
  rw [he] at hD ⊢
  have h₂ : 2 + fiberQuadratic (ratio z) ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h₂]
  ring

theorem fiberJacobian_fiberRadialField {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fiberJacobian w a z *ᵥ fiberRadialField z = fiberMap w a z := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      phaseRow_fiberRadialField z hD, fiberMap]
    ring
  | some i =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      ratioRow_fiberRadialField z hY i, fiberMap]
    ring

theorem fderiv_fiberDefining_radial {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberDefining w a) z (fiberRadialField z) = 2 * (fiberDefining w a z + 1) := by
  have hf (i : Option (Fin d)) :=
    (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hd (i : Option (Fin d)) :
      fderiv ℝ (fun q => ‖fiberMap w a q i‖ ^ 2) z (fiberRadialField z) =
        2 * ‖fiberMap w a z i‖ ^ 2 := by
    rw [(hf i |>.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul]
    change inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) +
      inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) = _
    rw [fderiv_fiberMap w a z _ hY i, congrFun (fiberJacobian_fiberRadialField w a z hY hD) i]
    simp [] <;> ring
  unfold fiberDefining
  rw [fderiv_sub_const, fderiv_fun_sum]
  · simp only [sum_apply, hd, ← Finset.mul_sum]
    ring
  · intro i _
    exact ((hf i).restrictScalars ℝ).norm_sq ℂ

theorem contDiffAt_radialHeight {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (radialHeight : (Index d → ℂ) → ℂ) z := by
  have hQ : ContDiffAt ℝ ⊤ (fun q => fiberQuadratic (ratio q)) z := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_ratio z hY i).mul (contDiffAt_ratio z hY i)
  have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
  have hDf : ContDiffAt ℝ ⊤ (fun q => fiberDenominator (ratio q)) z := by
    exact contDiffAt_const.add (hQ.div_const 2)
  have hN : ContDiffAt ℝ ⊤ (fun q => phi q - q none * fiberQuadratic (ratio q)) z :=
    (contDiffAt_phi_real z hY).sub (hYf.mul hQ)
  simpa only [radialHeight, div_eq_mul_inv, Pi.inv_apply] using! hN.mul (hDf.inv hD)

theorem contDiffAt_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none => exact contDiffAt_radialHeight z hY hD
  | some i =>
    cases i with
    | none => exact contDiffAt_radialHeight z hY hD
    | some i =>
      have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
      exact (contDiffAt_ratio z hY i).mul (hYf.add (contDiffAt_radialHeight z hY hD))

theorem radialHeight_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖radialHeight z‖ ≤ ‖z none‖ := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hD := fiberDenominator_norm_lower a z hr
  have hDpos : 0 < ‖fiberDenominator (ratio z)‖ := by linarith
  unfold radialHeight
  rw [norm_div, div_le_iff₀ hDpos]
  calc
    ‖phi z - z none * fiberQuadratic (ratio z)‖ ≤
        ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ := by
      simpa only [norm_mul] using norm_sub_le (phi z) (z none * fiberQuadratic (ratio z))
    _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 :=
      add_le_add hP (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ ‖z none‖ * ‖fiberDenominator (ratio z)‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hD (norm_nonneg (z none))]

theorem fiberRadialField_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberRadialField z‖ ≤ 2 * ‖z none‖ := by
  have hH := radialHeight_norm_le a z ha hay hr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖z none‖)).mpr
  intro i
  cases i with
  | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
  | some i =>
    cases i with
    | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
    | some i =>
      change ‖ratio z i * (z none + radialHeight z)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ 1 * (‖z none‖ + ‖radialHeight z‖) :=
          mul_le_mul (fiber_ratio_coordinate_le_one a z hr i) (norm_add_le _ _)
            (norm_nonneg _) (by norm_num)
        _ ≤ _ := by linarith

theorem fiberRadialField_norm_le_on_time_strip {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) (ht' : ‖imaginaryTime z‖ ≤ 4) :
    ‖fiberRadialField z‖ ≤ 24 := by
  have hb := fiberRadialField_norm_le a z ha (fiber_height_ge_scale a ha z hr ht) hr
  have hy := fiber_height_le_time a ha z hr ht
  linarith

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_RadialBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Scale-invariant bounds for the derivative of the actual radial transverse field. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem ratio_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    ratio (c • z) = ratio z := by
  funext i
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp [ratio, Complex.real_smul, mul_div_mul_left _ _ hc']

theorem phi_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    phi (c • z) = c • phi z := by
  have h := fiberDenominator_mul_height (c • z)
  rw [ratio_smul_real c hc z] at h
  have h' := fiberDenominator_mul_height z
  simp only [Pi.smul_apply, Complex.real_smul] at h ⊢
  linear_combination -h + (c : ℂ) * h'

theorem radialHeight_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    radialHeight (c • z) = c • radialHeight z := by
  unfold radialHeight
  rw [ratio_smul_real c hc z, phi_smul_real c hc z]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

theorem fiberRadialField_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    fiberRadialField (c • z) = c • fiberRadialField z := by
  funext i
  cases i with
  | none => exact radialHeight_smul_real c hc z
  | some i =>
    cases i with
    | none => exact radialHeight_smul_real c hc z
    | some i =>
      simp only [fiberRadialField, ratio_smul_real c hc z,
        radialHeight_smul_real c hc z, Pi.smul_apply, Complex.real_smul]
      ring

theorem homogeneous_one_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : ℝ) (hc : c ≠ 0) (x : E)
    (hhom : ∀ q, f (c • q) = c • f q)
    (hf : DifferentiableAt ℝ f x) (hfc : DifferentiableAt ℝ f (c • x)) :
    fderiv ℝ f (c • x) = fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun q => f (c • q)) (c • fderiv ℝ f x) x := by
    simpa only [hhom, Pi.smul_def] using! hf.hasFDerivAt.const_smul c
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] F => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hev
  have := congrArg (fun w : F => c⁻¹ • w) hev
  simpa only [inv_smul_smul₀ hc] using this

theorem fiberRadialField_fderiv_smul {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) (c • z) =
      fderiv ℝ fiberRadialField z := by
  apply homogeneous_one_fderiv _ c hc z (fiberRadialField_smul_real c hc)
  · exact (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
  · apply (contDiffAt_fiberRadialField (c • z) _ _).differentiableAt (by norm_num)
    · intro hz
      have hh := congrArg norm hz
      simp only [Pi.smul_apply, norm_smul, norm_zero] at hh
      exact (mul_ne_zero (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hY)) hh
    · simpa only [ratio_smul_real c hc z] using hD

theorem fiber_norm_eq_height {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z‖ = ‖z none‖ := by
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (ha.trans_le hay))
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hS : z (some none) = phi z - z none * fiberQuadratic (ratio z) / 2 := by
    have h := fiberDenominator_mul_height z
    unfold fiberDenominator at h
    linear_combination h
  apply le_antisymm _ (norm_le_pi_norm z none)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  cases i with
  | none => exact le_rfl
  | some i =>
    cases i with
    | none =>
      rw [hS]
      calc
        _ ≤ ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ / 2 := by
          convert norm_sub_le (phi z) (z none * fiberQuadratic (ratio z) / 2) using 1 ;
            simp []
        _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 / 2 := by
          gcongr
        _ ≤ ‖z none‖ := by nlinarith [norm_nonneg (z none)]
    | some i =>
      have he : z (some (some i)) = ratio z i * z none := by simp [ratio, hY]
      rw [he, norm_mul]
      exact (mul_le_mul_of_nonneg_right (fiber_ratio_coordinate_le_one a z hr i)
        (norm_nonneg _)).trans_eq (one_mul _)

def normalizedRadialSet (d : ℕ) : Set (Index d → ℂ) :=
  {z | ‖z‖ ≤ 1 ∧ ‖z none‖ = 1 ∧ (∑ i : Fin d, ‖z (some (some i))‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}

theorem isCompact_normalizedRadialSet (d : ℕ) : IsCompact (normalizedRadialSet d) := by
  have hp : Continuous (fun z : Index d → ℂ => ∑ i : Fin d, ‖z (some (some i))‖ ^ 2) := by fun_prop
  have hc : IsClosed (normalizedRadialSet d) := by
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    exact (isClosed_eq (continuous_apply none |>.norm) continuous_const).inter
      (isClosed_le hp continuous_const)
  apply (isCompact_closedBall (0 : Index d → ℂ) 1).of_isClosed_subset hc
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1

theorem normalizedRadialSet_domain {d : ℕ} {z : Index d → ℂ}
    (hz : z ∈ normalizedRadialSet d) : z none ≠ 0 ∧ fiberDenominator (ratio z) ≠ 0 := by
  have hY : z none ≠ 0 := by
    intro h
    have := hz.2.1
    simp [h] at this
  refine ⟨hY, fiberDenominator_ne_zero _ ?_⟩
  have hs : (∑ i : Fin d, ‖ratio z i‖ ^ 2) = ∑ i : Fin d, ‖z (some (some i))‖ ^ 2 := by
    simp [ratio, hz.2.1]
  rw [hs]
  exact lt_of_le_of_lt hz.2.2 (by norm_num)

theorem normalize_mem_radialSet {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none‖⁻¹ • z ∈ normalizedRadialSet d := by
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hc : ‖z none‖⁻¹ ≠ 0 := inv_ne_zero hy.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [norm_smul, fiber_norm_eq_height a z ha hay hr, hy.ne']
  · simp [Pi.smul_apply, hy.ne']
  · have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
    have hi (i : Fin d) : ‖(‖z none‖⁻¹ • z) (some (some i))‖ = ‖ratio z i‖ := by
      simp [Pi.smul_apply, ratio, div_eq_mul_inv, mul_comm]
    simpa only [hi] using hb

theorem fiberRadialField_fderiv_uniform_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : Index d → ℂ),
      0 < a → a ≤ ‖z none‖ → fiberDefining (1 / 10) a z ≤ 0 →
      ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖ ≤ C := by
  have hcont : ContinuousOn
      (fun z => ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖)
      (normalizedRadialSet d) := by
    intro z hz
    obtain ⟨hY, hD⟩ := normalizedRadialSet_domain hz
    exact ((contDiffAt_fiberRadialField z hY hD).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_normalizedRadialSet d).exists_bound_of_continuousOn hcont
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro a z ha hay hr
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hY := norm_ne_zero_iff.mp hy.ne'
  have hz := normalize_mem_radialSet a z ha hay hr
  have hb := hB _ hz
  rw [fiberRadialField_fderiv_smul _ (inv_ne_zero hy.ne') z hY
    (fiberDenominator_ne_zero_on_fiber a z hr)] at hb
  exact (le_abs_self _).trans (hb.trans (by linarith [le_abs_self B]))

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Fiber
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The fixed physical imaginary-time fiber, with `Z=(Y+S₁)/√2`. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

def physicalLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℝ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)

def physicalProjection (d : ℕ) : (Index d → ℂ) →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => Real.sqrt 2 • ContinuousLinearMap.proj none
    | some i => ContinuousLinearMap.proj (some (some i))

def physicalTimeOffset {d : ℕ} (τ : ℂ) : Index d → ℂ
  | none => (Real.sqrt 2)⁻¹ • τ
  | some none => -(Real.sqrt 2)⁻¹ • τ
  | some (some _) => 0

def physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Index d → ℂ :=
  physicalLift d q + physicalTimeOffset τ

def physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) : ℝ :=
  fiberDefining w a (physicalEmbedding τ q)

def physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Option (Fin d) → ℂ :=
  physicalProjection d (fiberRadialField (physicalEmbedding τ q))

theorem imaginaryTime_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    imaginaryTime (physicalEmbedding τ q) = τ := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [imaginaryTime, physicalEmbedding, physicalLift, physicalTimeOffset,
    ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg]
  field_simp
  linear_combination -τ * hs

theorem hasFDerivAt_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    HasFDerivAt (physicalEmbedding τ) (physicalLift d) q :=
  (physicalLift d).hasFDerivAt.add_const _

theorem contDiff_physicalEmbedding {d : ℕ} (τ : ℂ) :
    ContDiff ℝ ⊤ (physicalEmbedding (d := d) τ) :=
  (physicalLift d).contDiff.add contDiff_const

theorem physicalLift_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    physicalLift d (physicalRadialField τ q) = fiberRadialField (physicalEmbedding τ q) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none => simp [physicalLift, physicalProjection, physicalRadialField, hs]
  | some b =>
    cases b with
    | none => simp [physicalLift, physicalProjection, physicalRadialField, fiberRadialField, hs]
    | some i => rfl

theorem fderiv_physicalFiberDefining_radial {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    fderiv ℝ (physicalFiberDefining w a τ) q (physicalRadialField τ q) =
      2 * (physicalFiberDefining w a τ q + 1) := by
  have hr := (contDiffAt_fiberDefining w a (physicalEmbedding τ q) hY).differentiableAt (by norm_num)
  have he := hasFDerivAt_physicalEmbedding τ q
  have hh := hr.hasFDerivAt.comp q he
  rw [show physicalFiberDefining w a τ = fiberDefining w a ∘ physicalEmbedding τ from rfl,
    hh.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, physicalLift_physicalRadialField,
    Function.comp_apply] using fderiv_fiberDefining_radial w a (physicalEmbedding τ q) hY hD

theorem physical_radial_transverse_coefficient {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q (physicalRadialField τ q) +
      (physicalFiberDefining (1 / 10) a τ q) ^ 2 := by
  rw [fderiv_physicalFiberDefining_radial _ _ _ _ hY
    (fiberDenominator_ne_zero_on_fiber _ _ hr)]
  nlinarith [sq_nonneg (physicalFiberDefining (1 / 10) a τ q + 1)]

theorem contDiffAt_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalRadialField τ) q :=
  (physicalProjection d).contDiff.contDiffAt.comp q
    ((contDiffAt_fiberRadialField _ hY hD).comp q (contDiff_physicalEmbedding τ).contDiffAt)

theorem contDiffAt_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalFiberDefining w a τ) q :=
  (contDiffAt_fiberDefining w a _ hY).comp q (contDiff_physicalEmbedding τ).contDiffAt

theorem physicalFiberDefining_ge_neg_one {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) : -1 ≤ physicalFiberDefining w a τ q := by
  have : 0 ≤ ∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change -1 ≤ (∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2) - 1
  linarith

theorem physicalLift_norm_le (d : ℕ) : ‖physicalLift d‖ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  have h0 : ‖(Real.sqrt 2)⁻¹ • v none‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc
      _ ≤ 1 * ‖v none‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (norm_nonneg _)
      _ ≤ ‖v‖ := by simpa only [one_mul] using norm_le_pi_norm v none
  cases b with
  | none => exact h0
  | some b =>
    cases b with
    | none => exact h0
    | some i => exact norm_le_pi_norm v (some i)

theorem physicalProjection_norm_le (d : ℕ) : ‖physicalProjection d‖ ≤ 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    change ‖Real.sqrt 2 • v none‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (norm_le_pi_norm v none) (norm_nonneg _) (by norm_num)
  | some i =>
    exact (norm_le_pi_norm v (some (some i))).trans (by nlinarith [norm_nonneg v])

theorem physicalRadialField_uniform_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ‖physicalRadialField τ q‖ ≤ 48 ∧ ‖fderiv ℝ (physicalRadialField τ) q‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := fiberRadialField_fderiv_uniform_bound d
  refine ⟨2 * B, by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  have hay : a ≤ ‖z none‖ := fiber_height_ge_scale a ha z hr (by simpa only [htime] using ht)
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hD := fiberDenominator_ne_zero_on_fiber a z hr
  have hnorm : ‖fiberRadialField z‖ ≤ 24 := fiberRadialField_norm_le_on_time_strip a z ha hr
    (by simpa only [htime] using ht) (by simpa only [htime] using ht')
  constructor
  · exact ((physicalProjection d).le_opNorm _).trans
      ((mul_le_mul (physicalProjection_norm_le d) hnorm (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  · have hv := (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
    have hh := (physicalProjection d).hasFDerivAt.comp q
      (hv.hasFDerivAt.comp q (hasFDerivAt_physicalEmbedding τ q))
    change ‖fderiv ℝ (physicalProjection d ∘ fiberRadialField ∘ physicalEmbedding τ) q‖ ≤ 2 * B
    rw [hh.fderiv]
    calc
      _ ≤ ‖physicalProjection d‖ * (‖fderiv ℝ fiberRadialField z‖ * ‖physicalLift d‖) :=
        ((physicalProjection d).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * (B * 1) := by
        gcongr
        · exact physicalProjection_norm_le d
        · exact hb a z ha hay hr
        · exact physicalLift_norm_le d
      _ = _ := by ring

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual quaternionic Hessian of the physically normalized fixed-time fiber. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

def physicalComplexLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℂ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)

def physicalFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ := fun i b => match b with
  | none => (Real.sqrt 2)⁻¹ • (fiberJacobian w a z i none + fiberJacobian w a z i (some none))
  | some j => fiberJacobian w a z i (some (some j))

def physicalQuaternionJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := fun i b => complexK (physicalFiberJacobian w a z i b)

def physicalFiberHessian {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := OAI.Analysis.Calculus.Quaternion.imaginaryHessian (physicalFiberDefining w a τ) q

def physicalQuaternionScale {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q
  | none => (Real.sqrt 2)⁻¹ • v none
  | some i => v (some i)

def physicalQuaternionLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q :=
  fiberSpatialLift (physicalQuaternionScale v)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Background
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform nondegeneracy of the background on physical spatial fibers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

def physicalPhaseRow {d : ℕ} (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (Real.sqrt 2)⁻¹ • (1 - fiberQuadratic (ratio z) / 2)
  | some i => ratio z i

def physicalBackgroundHessian {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun p => ‖phi (physicalEmbedding τ p)‖ ^ 2) q

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Compact physical fibers and a nonsingular collar. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem fiber_collar_ratio_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ (1 / 50 : ℝ) := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  norm_num at hr
  linarith

theorem fiber_collar_phase_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (hr : fiberDefining (1 / 10) a z ≤ 1) : ‖phi z‖ ≤ a / 5 := by
  rw [fiberDefining_formula] at hr
  have hW : 0 ≤ (∑ i, ‖ratio z i‖ ^ 2) / (1 / 10 : ℝ) ^ 2 := by positivity
  have hp : 100 * ‖phi z‖ ^ 2 / a ^ 2 ≤ 2 := by linarith
  have hp' := (div_le_iff₀ (sq_pos_of_pos ha)).mp hp
  nlinarith [norm_nonneg (phi z)]

theorem fiber_collar_denominator_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ ∧
      ‖fiberDenominator (ratio z)‖ ≤ (101 / 100 : ℝ) := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_collar_ratio_bound a z hr)
  have hq : ‖fiberQuadratic (ratio z) / 2‖ ≤ (1 / 100 : ℝ) := by
    rw [norm_div]
    norm_num
    linarith
  have hu := norm_add_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  have hl := norm_sub_norm_le (1 : ℂ) (-(fiberQuadratic (ratio z) / 2))
  simp only [norm_one, norm_neg, sub_neg_eq_add] at hu hl
  change (99 / 100 : ℝ) ≤ ‖1 + fiberQuadratic (ratio z) / 2‖ ∧
    ‖1 + fiberQuadratic (ratio z) / 2‖ ≤ (101 / 100 : ℝ)
  constructor <;> linarith

theorem fiber_collar_height_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (ht : a ≤ ‖imaginaryTime z‖) (hr : fiberDefining (1 / 10) a z ≤ 1) :
    a ≤ ‖z none‖ ∧ ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hP := fiber_collar_phase_bound a z ha hr
  obtain ⟨hDl, hDu⟩ := fiber_collar_denominator_bounds a z hr
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    linear_combination -(fiberDenominator_mul_height z)
  have hT : ‖z none - z (some none)‖ ≤ ‖fiberDenominator (ratio z)‖ * ‖z none‖ + ‖phi z‖ := by
    rw [he]
    simpa only [norm_mul] using norm_sub_le (fiberDenominator (ratio z) * z none) (phi z)
  have hY : ‖fiberDenominator (ratio z)‖ * ‖z none‖ ≤ ‖z none - z (some none)‖ + ‖phi z‖ := by
    rw [← norm_mul, fiberDenominator_mul_height]
    exact norm_add_le _ _
  rw [imaginaryTime_norm] at hT hY
  have hsl : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hTlower := mul_le_mul_of_nonneg_left hsl (norm_nonneg (imaginaryTime z))
  have hTupper := mul_le_mul_of_nonneg_left hsu (norm_nonneg (imaginaryTime z))
  have hDlower := mul_le_mul_of_nonneg_right hDl (norm_nonneg (z none))
  have hDupper := mul_le_mul_of_nonneg_right hDu (norm_nonneg (z none))
  constructor <;> nlinarith

theorem physicalEmbedding_first {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Real.sqrt 2 • physicalEmbedding τ q none - τ = q none := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp [physicalEmbedding, physicalLift, physicalTimeOffset, smul_add, hs]

theorem physical_fiber_collar_norm_bound {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) : ‖q‖ ≤ 7 * ‖τ‖ := by
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  obtain ⟨hyl, hyu⟩ := fiber_collar_height_bounds a z ha (by simpa only [htime] using ht) hr
  rw [htime] at hyu
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hyl).ne'
  have hW := fiber_collar_ratio_bound a z hr
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    rw [← physicalEmbedding_first τ q]
    calc
      _ ≤ ‖Real.sqrt 2 • z none‖ + ‖τ‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z none‖ + ‖τ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
      _ ≤ _ := by linarith
  | some i =>
    have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
    have hi' : ‖ratio z i‖ ≤ 1 := by nlinarith [norm_nonneg (ratio z i)]
    have he : q (some i) = ratio z i * z none := by
      calc
        q (some i) = z (some (some i)) := by
          simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]
        _ = ratio z i * z none := by simp [ratio, hY]
    rw [he, norm_mul]
    have hb := mul_le_mul_of_nonneg_right hi' (norm_nonneg (z none))
    nlinarith [norm_nonneg τ]

theorem isClosed_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsClosed {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  let S : Set (Option (Fin d) → ℂ) := {q | a ≤ ‖physicalEmbedding τ q none‖}
  have hS : IsClosed S := isClosed_le continuous_const
    (((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).norm)
  have hc : ContinuousOn (physicalFiberDefining (1 / 10) a τ) S := by
    intro q hq
    exact (contDiffAt_physicalFiberDefining (1 / 10) a τ q
      (norm_ne_zero_iff.mp (ha.trans_le hq).ne')).continuousAt.continuousWithinAt
  have he : {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} =
      {q ∈ S | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
    ext q
    constructor
    · intro hq
      refine ⟨?_, hq⟩
      exact (fiber_collar_height_bounds a (physicalEmbedding τ q) ha
        (by simpa only [imaginaryTime_physicalEmbedding] using ht) (hq.trans hb)).1
    · exact fun hq => hq.2
  rw [he]
  exact hS.isClosed_le hc continuousOn_const

theorem isCompact_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsCompact {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) (7 * ‖τ‖)).of_isClosed_subset
    (isClosed_physical_fiber_sublevel a τ ha ht b hb)
  intro q hq
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    physical_fiber_collar_norm_bound a τ q ha ht (hq.trans hb)

/-- A compact collar, uniformly separated from both rational singularity loci. -/
theorem physical_fiber_collar_separation {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (q : Option (Fin d) → ℂ)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) :
    a ≤ ‖physicalEmbedding τ q none‖ ∧
      (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ :=
  ⟨(fiber_collar_height_bounds a (physicalEmbedding τ q) ha
      (by simpa only [imaginaryTime_physicalEmbedding] using ht) hr).1,
    (fiber_collar_denominator_bounds a (physicalEmbedding τ q) hr).1⟩

def physicalRegularDomain {d : ℕ} (τ : ℂ) : Set (Option (Fin d) → ℂ) :=
  {q | physicalEmbedding τ q none ≠ 0 ∧ fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0}

theorem isOpen_physicalRegularDomain {d : ℕ} (τ : ℂ) :
    IsOpen (physicalRegularDomain (d := d) τ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hY : ContinuousAt (fun p => physicalEmbedding τ p none) q :=
    ((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).continuousAt
  have hQ : ContinuousAt (fun z : Index d → ℂ => fiberDenominator (ratio z))
      (physicalEmbedding τ q) := by
    have hp : ContDiffAt ℝ ⊤ (fun z : Index d → ℂ => fiberQuadratic (ratio z))
        (physicalEmbedding τ q) := by
      apply ContDiffAt.sum
      intro i _
      exact (contDiffAt_ratio _ hq.1 i).mul (contDiffAt_ratio _ hq.1 i)
    exact (contDiffAt_const.add (hp.div_const 2)).continuousAt
  have hD := hQ.comp (contDiff_physicalEmbedding τ).continuous.continuousAt
  exact Filter.inter_mem (hY.eventually_ne hq.1) (hD.eventually_ne hq.2)

theorem physical_fiber_collar_subset_regular {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ 1} ⊆
      physicalRegularDomain τ := by
  intro q hq
  obtain ⟨hy, hd⟩ := physical_fiber_collar_separation a τ ha ht q hq
  exact ⟨norm_ne_zero_iff.mp (ha.trans_le hy).ne',
    norm_ne_zero_iff.mp (show 0 < ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ by linarith).ne'⟩

theorem contDiffOn_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalFiberDefining (d := d) w a τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalFiberDefining w a τ q hq.1).contDiffWithinAt

theorem contDiffOn_physicalRadialField {d : ℕ} (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalRadialField (d := d) τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalRadialField τ q hq.1 hq.2).contDiffWithinAt

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The explicit biholomorphic inverse in physical fixed-time coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

def physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => phi (physicalEmbedding τ q) / a
  | some i => ratio (physicalEmbedding τ q) i

def inverseHeight {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℂ :=
  (Real.sqrt 2 • τ + a • u none) / fiberDenominator (fun i => u (some i))

def physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => Real.sqrt 2 • inverseHeight a τ u - τ
  | some i => u (some i) * inverseHeight a τ u

theorem physicalEmbedding_inverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    physicalEmbedding τ (physicalFiberInverse a τ u) =
      fiberInverse (Real.sqrt 2 • τ) (fun i => u (some i)) (a • u none) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none =>
    simp [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
      inverseHeight, fiberInverse, Complex.real_smul, mul_sub, hs0]
  | some b =>
    cases b with
    | none =>
      simp only [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
        inverseHeight, fiberInverse, Pi.add_apply, ContinuousLinearMap.pi_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_neg]
      field_simp
      linear_combination τ * hs
    | some i => simp [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
        inverseHeight, fiberInverse]

theorem physicalCoordinates_right_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalFiberCoordinates a τ (physicalFiberInverse a τ u) = u := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  funext b
  cases b with
  | none =>
    simp only [physicalFiberCoordinates, physicalEmbedding_inverse]
    rw [phi_fiberInverse (Real.sqrt 2 • τ) (a • u none) (fun i => u (some i)) hN hD]
    simp only [Complex.real_smul]
    exact mul_div_cancel_left₀ _ ha'
  | some i =>
    simp only [physicalFiberCoordinates, physicalEmbedding_inverse,
      ratio_fiberInverse _ _ _ hN hD]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Jacobian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The real Jacobian of the inverse physical fiber coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Topology

def physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℝ :=
  (fderiv ℝ (physicalFiberInverse a τ) u).det

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Parameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A fixed compact parameter ball for the physical fibers. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

def fiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)}

theorem fiberParameterBall_coordinate {d : ℕ} {u : Option (Fin d) → ℂ}
    (hu : u ∈ fiberParameterBall d) (i : Option (Fin d)) : ‖u i‖ ≤ (1 / 10 : ℝ) := by
  have hi : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  change (∑ j, ‖u j‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
  nlinarith [norm_nonneg (u i)]

theorem fiberParameterBall_denominator {d : ℕ} {u : Option (Fin d) → ℂ}
    (hu : u ∈ fiberParameterBall d) : fiberDenominator (fun i => u (some i)) ≠ 0 := by
  apply fiberDenominator_ne_zero
  change (∑ j, ‖u j‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
  rw [Fintype.sum_option] at hu
  nlinarith [sq_nonneg ‖u none‖]

theorem fiberParameterBall_numerator {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) {u : Option (Fin d) → ℂ} (hu : u ∈ fiberParameterBall d) :
    Real.sqrt 2 • τ + a • u none ≠ 0 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  intro hz
  have he : Real.sqrt 2 • τ = -(a • u none) := eq_neg_of_add_eq_zero_left hz
  have hn := congrArg norm he
  rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ha] at hn
  have hc := fiberParameterBall_coordinate hu none
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg τ)]

theorem physical_inverse_defining {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalFiberDefining (1 / 10) a τ (physicalFiberInverse a τ u) =
      100 * (∑ i, ‖u i‖ ^ 2) - 1 := by
  have he := physicalCoordinates_right_inverse a τ u ha hN hD
  have h0 := congrFun he none
  have hW (i : Fin d) := congrFun he (some i)
  change phi (physicalEmbedding τ (physicalFiberInverse a τ u)) / (a : ℂ) = u none at h0
  change ∀ i : Fin d, ratio (physicalEmbedding τ (physicalFiberInverse a τ u)) i = u (some i) at hW
  unfold physicalFiberDefining fiberDefining
  simp only [Fintype.sum_option, fiberMap, hW]
  have hc : 10 * phi (physicalEmbedding τ (physicalFiberInverse a τ u)) / (a : ℂ) = 10 * u none := by
    rw [mul_div_assoc, h0]
  rw [hc]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow]
  norm_num
  rw [← Finset.sum_div]
  ring

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Volume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Two-sided small-time bounds for the ordinary real-volume Jacobian. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

def normalizedInverseParameters (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {τ : ℂ | 1 ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4} ×ˢ fiberParameterBall d

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Sobolev_Reflection_Coefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Polynomial
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

def reflectionNode {N : ℕ} (j : Fin N) : ℝ := -((j.val : ℝ)+1)

def reflectionCoefficient (N : ℕ) (j : Fin N) : ℝ :=
  (Lagrange.basis Finset.univ reflectionNode j).eval 1

end OAI.Analysis.Normed.Function.Sobolev
end
end

section
-- module Solutions.OAIQ538LS.Calculus_FiniteExtension_Halfspace_Extension_Map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normal dilations of a general complemented coordinate halfspace. -/

noncomputable section
open Set
namespace OAI.Analysis.Calculus.FiniteExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def reflectionLinear (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν

end OAI.Analysis.Calculus.FiniteExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_FiniteExtension_Halfspace_Extension_Taylor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Finite reflected Taylor series on the negative halfspace. -/

noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

open OAI.Analysis.Normed.Function.Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def reflectedValue (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j • f (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x)

def reflectedTaylor (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
    (p (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x) m).compContinuousLinearMap
      (fun _ => reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))

end OAI.Analysis.Calculus.FiniteExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_HalfspaceMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Finite triangular moment blocks for a smooth halfspace extension.
The n-th block annihilates every lower normal derivative and has unit
n-th moment. Later blocks can therefore be made arbitrarily small without
changing moments which have already been fixed. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace OAI.Analysis.Calculus.SmoothExtension

def momentNode (n : ℕ) (j : Fin (n+1)) : ℝ := -((j.val : ℝ)+1)

def topMomentWeight (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (Lagrange.basis Finset.univ (momentNode n) j).coeff n

def scaledMomentNode (n : ℕ) (R : ℝ) (j : Fin (n+1)) : ℝ := R*momentNode n j

def scaledMomentWeight (n : ℕ) (c R : ℝ) (j : Fin (n+1)) : ℝ :=
  c / R^n * topMomentWeight n j

theorem scaledMomentWeight_abs_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : 0 < R) :
    (∑ j : Fin (n+1), |scaledMomentWeight n c R j| * |scaledMomentNode n R j| ^ q) =
      (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| * |momentNode n j| ^ q) /
        R^(n-q) := by
  simp only [scaledMomentWeight, scaledMomentNode, abs_mul, abs_div, abs_pow,
    abs_of_pos hR]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hn : R^n = R^q * R^(n-q) := by rw [← pow_add, Nat.add_sub_of_le hq]
  rw [hn]
  field_simp
  simp only [mul_pow]
  ring

theorem exists_scale_small_moments (n : ℕ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ q : ℕ, q < n →
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ q) ≤ ε := by
  open Filter in
  have he : ∀ q : Fin n, ∀ᶠ R : ℝ in atTop,
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ (q:ℕ)) ≤ ε := by
    intro q
    have ht : Tendsto (fun R : ℝ =>
        (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| *
          |momentNode n j|^(q:ℕ)) / R^(n-(q:ℕ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with R he hR
    rw [scaledMomentWeight_abs_moment n q q.isLt.le c R hR]
    exact he.le
  open Filter in
  obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Filter.eventually_all.2 he)).exists
  exact ⟨R,hR,fun q hq => h ⟨q,hq⟩⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_HalfspaceCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Countably many reflection coefficients matching every normal jet. -/
noncomputable section
open scoped BigOperators
open Filter
namespace OAI.Analysis.Calculus.SmoothExtension

def momentScale (n : ℕ) (c : ℝ) : ℝ :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose

def blockWeight (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentWeight n c (momentScale n c) j

def blockNode (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentNode n (momentScale n c) j

def blockMoment (n : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  ∑ j : Fin (n+1), blockWeight n c j * blockNode n c j ^ q

def momentResidual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, q => momentResidual n q - blockMoment n (momentResidual n n) q

def seeleyWeight (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockWeight i.1 (momentResidual i.1 i.1) i.2

def seeleyNode (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockNode i.1 (momentResidual i.1 i.1) i.2

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_HalfspaceReflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The countable reflection operator and summable bounds for every jet. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.Calculus.FiniteExtension

abbrev ReflectionIndex := Σ n : ℕ, Fin (n+1)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def seeleyReflection (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑' i : ReflectionIndex, seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

def smoothReciprocal (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) / t

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Lattice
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

def latticeShiftHom (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp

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

def vectorPeriodization (L : T →+ E) (f : E → F) (x : E) : F :=
  ∑' z, f (x + L z)

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Wave_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace OAI.Analysis.Fourier.Wave

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2

/-- In mathlib's Fourier convention this is the symbol of the physical
half-wave propagator, expressed in cycles rather than angular frequency. -/
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]

theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop

theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

/-- Multiplication by the unimodular half-wave symbol on Fourier-side `L²`. -/
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _

theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _

@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

/-- The Euclidean half-wave propagator, defined using the unitary `L²` Fourier transform. -/
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))

/-- Conservation of the `L²` norm, without assumptions on dimension or time. -/
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]

@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]

theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]

@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ

theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]

theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]

theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring

/-- The spectral phase action is unitary and has inverse at time `-t`. -/
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t

/-- Unitarity of the physical half-wave flow. -/
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)

@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl

@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]

end OAI.Analysis.Fourier.Wave
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

/-!
Exact analytic targets from `sections/introduction.tex`.

These are propositions, not asserted theorems. Their proofs require the current,
Dirichlet, concentration, and transfer constructions. Fourier integrals use the
angular-frequency normalization of the manuscript. Extended norms retain
infinite values; the hypotheses and conclusions explicitly require integrability
where needed.
-/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
def smoothingOrder (n : ℕ) (p : ℝ) : ℝ := max 0 (((n : ℝ) - 1) / 2 - n / p)

/-- The angular-frequency Fourier transform in the introduction. -/
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

/-- The exact oscillatory integral defining `U(t)` in the manuscript. -/
def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)

/-- The multiplier `J^s`, with `J = (I - Δ)^(1/2)`. -/
def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)

def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)

def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))

/-- Theorem `thm:local-smoothing`, including the zero-loss `p=2` case.
No local-smoothing estimate is included as a hypothesis. -/
def EuclideanLocalSmoothing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) volume

/-- Theorem `thm:main`, with compactly supported smooth cutoffs away from zero. -/
def LogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : Space n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm f (ENNReal.ofReal (criticalExponent n)) volume

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BesselPotential_SchwartzMultiplier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal

namespace OAI.Analysis.Fourier.BesselPotential

/-- A Schwartz Fourier multiplier written with the manuscript's angular
frequencies. Its coercion is the actual inverse integral when the symbol
has temperate growth. -/
def angularSchwartzMultiplier {n : ℕ} (m : Space n → ℝ)
    (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => m ((2*Real.pi) • ξ)) f

def besselPotentialSchwartz {n : ℕ} (s : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  angularSchwartzMultiplier (fun ξ => (1+‖ξ‖^2)^(s/2)) f

end OAI.Analysis.Fourier.BesselPotential
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Dilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- Real scalar dilation as a continuous linear equivalence. -/
def realDilationEquiv (n : ℕ) (r : ℝ) (hr : r ≠ 0) : Space n ≃L[ℝ] Space n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def schwartzDilate {n : ℕ} (r : ℝ) (hr : r ≠ 0) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realDilationEquiv n r hr) f

@[simp] theorem schwartzDilate_apply {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : schwartzDilate r hr f x = f (r • x) := rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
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

/-- The phase in the semiclassically rescaled Euclidean half-wave kernel. -/
noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖

noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)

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

section WaveParameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def waveParameterCompact : Set (E × ℝ) :=
  Metric.sphere 0 1 ×ˢ Set.Icc 0 ((2 : ℝ) / 3)

/-- The rescaled Euclidean kernel, with the Fourier normalization absorbed
into the amplitude. -/
noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ

end WaveParameters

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

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_rc5eb5d_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_rc5eb5d_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_rc5eb5d_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
/-- Integer frequency vectors in Euclidean coordinates. -/
def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Annular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- The compact family obtained by normalizing a Bessel potential on an
annulus. The parameter λ will be the reciprocal of the frequency scale. -/
def annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) (z : ℝ × Space n) : ℂ :=
  ((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) * χ z.2

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_L2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

@[simp] theorem smoothingOrder_two (n : ℕ) : smoothingOrder n 2 = 0 := by
  unfold smoothingOrder
  have h : ((n : ℝ) - 1) / 2 - n / 2 = -(1 / 2 : ℝ) := by ring
  rw [h]
  norm_num

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_TimeReversal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem schwartzConj_apply {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    schwartzConj f x = conj (f x) := rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_Shell
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

def spatialPhase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)

@[simp] theorem norm_spatialPhase {n : ℕ} (x ξ : Space n) : ‖spatialPhase x ξ‖ = 1 := by
  simp [spatialPhase, Complex.norm_exp]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Projection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- A smooth annular cutoff, applied in the manuscript's angular-frequency convention. -/
def annularProject {n : ℕ} (χ : Space n → ℂ) (h : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) f

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set Metric Filter _root_.MeasureTheory
open scoped ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

/-- The low-frequency cutoff for the inhomogeneous frequency decomposition. -/
def smoothingLowBump (n : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 8
  rOut := 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def smoothingLowCutoff {n : ℕ} (ξ : Space n) : ℂ := smoothingLowBump n ξ

/-- Its dilated differences give the annular pieces, at scales `2⁻ʲ`. -/
def smoothingAnnularCutoff {n : ℕ} (ξ : Space n) : ℂ :=
  smoothingLowCutoff ((1 / 2 : ℝ) • ξ) - smoothingLowCutoff ξ

def smoothingDyadicScale (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

def smoothingDyadicLog (j : ℕ) : ℝ := 1 + Real.log (1 / smoothingDyadicScale j)

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_ConvolutionRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

/-! Regularity of the actual convolutions entering the finite-vector sharp
argument. In particular its `L¹` hypothesis follows from kernel decay. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal Convolution

noncomputable def convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) : H :=
  ∫ y, f y • K (x - y)

end OAI.Analysis.Fourier.SquareFunction
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_Truncation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def amplitudeLow {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | ‖f x‖ ≤ t}.indicator f

def amplitudeHigh {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | t < ‖f x‖}.indicator f

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation


def finiteInterpolationConstant (q₀ p q₁ : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q₀)) + .ofReal (p / (q₁ - p))) ^ (1 / p)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Wave
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

open OAI.Analysis.Fourier.WavePackets

def waveKernel {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) (x : Space n) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h t x

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularRescaling
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform

def angularChartRescale {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases (ξ 0) (fun i => γ * ξ i.succ + c i * ξ 0))

@[simp] theorem angularChartRescale_zero {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : angularChartRescale γ c ξ 0 = ξ 0 := rfl

@[simp] theorem angularChartRescale_succ {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) (i : Fin d) :
    angularChartRescale γ c ξ i.succ = γ * ξ i.succ + c i * ξ 0 := by
  simp [angularChartRescale]

end OAI.Analysis.Fourier.WavePackets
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

/-- A real spatial displacement written in the null coordinates. -/
def nullSpatialShift {d : ℕ} (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => -x none / Real.sqrt 2
  | some none => -x none / Real.sqrt 2
  | some (some i) => -x (some i)

def spatialCubeVector {d : ℕ} (t : OAI.Analysis.Calculus.Current.SpatialCube d) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (t i : ℝ))

/-- Kernel periodization in the lattice `100 R ℤⁿ`, expressed on a fixed
compact cube. In a sector frame `R` is the physical orthogonal lattice map. -/
def latticeKernelMeasure {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h : ℝ) : Measure (OAI.Analysis.Calculus.Current.SpatialCube d) :=
  (OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).map (fun x => OAI.Analysis.Calculus.Current.wrapSpatial d (R.symm x))

def latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (t : OAI.Analysis.Calculus.Current.SpatialCube d) : OAI.Analysis.Calculus.Current.Index d → ℝ :=
  nullSpatialShift (R (spatialCubeVector t))

variable {d : ℕ} {ι : Type*} [Fintype ι]

local instance instContinuousENormMatrixIndexQuaternionReal_rc5eb5d_1 : ContinuousENorm (Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
/-- The same source current on a lattice that is not assumed axis-aligned. -/
def latticeRegularizedCurrent (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.regularizedCurrent (latticeKernelMeasure R h) (latticeCubeShift R) h a κ cR cI v x z

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentCovariance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

/-- Apply one real change of variable index identically to every slot. -/
noncomputable def slotLift {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun p q => if p.2 = q.2 then R p.1 q.1 else 0

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentTransform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix ContDiff

local instance instContinuousSMulRealMatrixFinQuaternion_solutions_rc5eb5d_1 {n : ℕ} : ContinuousSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousSMul ℝ (Fin n → Fin n → Quaternion ℝ))
local instance instContinuousConstSMulRealMatrixFinQuaternion_solutions_rc5eb5d_1 {n : ℕ} : ContinuousConstSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Fin n → Fin n → Quaternion ℝ))
noncomputable def matrixConjugationCLM {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun M := (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by simp []
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.mul_apply]
    fun_prop

noncomputable def rotatedCurrent {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  matrixConjugationCLM R ∘ A ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullRotation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

/-- The manuscript's orthogonal change `(T,b,x) ↦ (t,s,x)`:
`t=(T+b)/sqrt 2`, `s=(b-T)/sqrt 2`. -/
noncomputable def nullRotation (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Fin.cases
    (Fin.cases (Real.sqrt 2)⁻¹ (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
    (Fin.cases
      (Fin.cases (-(Real.sqrt 2)⁻¹) (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
      (fun i => Fin.cases 0 (Fin.cases 0 (fun j => if i = j then 1 else 0))))

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current

def nullIndexEquiv (d : ℕ) : Fin (d + 2) ≃ OAI.Analysis.Calculus.Current.Index d :=
  (finSuccEquiv (d + 1)).trans (Equiv.optionCongr (finSuccEquiv d))

@[simp] theorem nullIndexEquiv_zero (d : ℕ) : nullIndexEquiv d 0 = none := by
  simp [nullIndexEquiv]

@[simp] theorem nullIndexEquiv_one (d : ℕ) : nullIndexEquiv d 1 = some none := by
  change (Equiv.optionCongr (finSuccEquiv d)) (some 0) = some none
  simp

@[simp] theorem nullIndexEquiv_transverse (d : ℕ) (i : Fin d) :
    nullIndexEquiv d i.succ.succ = some (some i) := by
  simp [nullIndexEquiv]

def nullCoordinateProjection (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] OAI.Analysis.Calculus.Current.CurrentSpace d :=
  (ContinuousLinearMap.pi fun i => EuclideanSpace.proj ((nullIndexEquiv d).symm i, 0)).prod
    (ContinuousLinearMap.pi fun i =>
      Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 1)) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 2)))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullCurrent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

def nullMatrixReindex (d : ℕ) : (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ]
    (Fin (d + 2) → Fin (d + 2) → Quaternion ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (nullIndexEquiv d j) : (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ] Quaternion ℝ).comp
      (ContinuousLinearMap.proj (nullIndexEquiv d i) :
        (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ] (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))

@[simp] theorem nullMatrixReindex_apply (d : ℕ) (M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ)
    (i j : Fin (d + 2)) : nullMatrixReindex d M i j = M (nullIndexEquiv d i) (nullIndexEquiv d j) := rfl

def nullIndexedCurrent {d : ℕ} (A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Fin (d + 2) → Fin (d + 2) → Quaternion ℝ :=
  nullMatrixReindex d ∘ A ∘ nullCoordinateProjection d

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Current
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

def physicalToNullCurrentPoint (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : OAI.Analysis.Calculus.Current.CurrentSpace d :=
  nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)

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

def euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1)) :
    EuclideanSpace ℝ ι ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + 1) => ℝ) c)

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

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

def spatialInjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun x := WithLp.toLp 2 (fun p => Fin.cases 0 (fun i => x (i, p.2)) p.1)
  map_add' x y := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c x := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

def spatialInjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  (spatialInjectionLinear n s).toContinuousLinearMap

def timeInjection (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  WithLp.toLp 2 (fun p => Fin.cases (z (0, p.2)) (fun _ => 0) p.1)

def fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s := timeInjection n s z + spatialInjection n s y

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ProductVolume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Volume-preserving real/complex separation of the three spatial slots. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory
open scoped ContDiff

def complexRealCoordinates (ι : Type*) : (ι → ℂ) ≃ᵐ (ι × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)).trans
    (MeasurableEquiv.curry ι (Fin 2) ℝ).symm

def spatialRealComplexIndex (ι : Type*) : (ι ⊕ (ι × Fin 2)) ≃ (ι × Fin 3) where
  toFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases ?_ (fun j => ?_) j <;> rfl

def spatialRealComplexEquiv (ι : Type*) :
    EuclideanSpace ℝ (ι × Fin 3) ≃ᵐ ((ι → ℝ) × (ι → ℂ)) :=
  (MeasurableEquiv.toLp 2 ((ι × Fin 3) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.refl (ι → ℝ)).prodCongr (complexRealCoordinates ι).symm)

def spatialRealComplexEmbedding (ι : Type*) (x : ι → ℝ) (q : ι → ℂ) :
    EuclideanSpace ℝ (ι × Fin 3) := (spatialRealComplexEquiv ι).symm (x, q)

theorem spatialRealComplexEmbedding_apply (ι : Type*) (x : ι → ℝ) (q : ι → ℂ)
    (i : ι) (j : Fin 3) :
    spatialRealComplexEmbedding ι x q (i, j) = ![x i, (q i).re, (q i).im] j := by
  fin_cases j <;> rfl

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

def physicalSpatialEquiv (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  (spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))

def physicalSpatialEmbedding (d : ℕ) (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 := (physicalSpatialEquiv d).symm (x, q)

theorem physicalSpatialEmbedding_eq (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialEmbedding d x q =
      spatialRealComplexEmbedding (Fin (d + 1)) x (fun i => q (finSuccEquiv d i)) := rfl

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

def energyComplexTime (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) : ℂ :=
  (z (0, 1) : ℂ) + Complex.I * (z (0, 2) : ℂ)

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

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

def physicalSpatialProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj ((finSuccEquiv d).symm i, 1)) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj ((finSuccEquiv d).symm i, 2))

theorem physicalSpatialProjection_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Option (Fin d)) :
    physicalSpatialProjection d y i =
      (y ((finSuccEquiv d).symm i, 1) : ℂ) +
        Complex.I * (y ((finSuccEquiv d).symm i, 2) : ℂ) := rfl

theorem physicalSpatialProjection_embedding (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialProjection d (physicalSpatialEmbedding d x q) = q := by
  ext i
  simp [physicalSpatialProjection_apply, physicalSpatialEmbedding_eq,
    spatialRealComplexEmbedding_apply, Complex.ext_iff]

theorem physicalSpatialProjection_eq (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialProjection d y = (physicalSpatialEquiv d y).2 := by
  have h := physicalSpatialProjection_embedding d (physicalSpatialEquiv d y).1
    (physicalSpatialEquiv d y).2
  simpa only [physicalSpatialEmbedding, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h

theorem physicalSpatialEquiv_fst (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Fin (d + 1)) : (physicalSpatialEquiv d y).1 i = y (i, 0) := by
  have h : physicalSpatialEmbedding d (physicalSpatialEquiv d y).1
      (physicalSpatialEquiv d y).2 = y :=
    (physicalSpatialEquiv d).symm_apply_apply y
  have hi := congrArg (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 => z (i, 0)) h
  simpa only [physicalSpatialEmbedding_eq, spatialRealComplexEmbedding_apply,
    Matrix.cons_val_zero] using hi

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

@[simp] theorem nullIndexEquiv_symm_none (d : ℕ) :
    (nullIndexEquiv d).symm none = 0 :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_zero d).symm

@[simp] theorem nullIndexEquiv_symm_some_none (d : ℕ) :
    (nullIndexEquiv d).symm (some none) = 1 :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_one d).symm

@[simp] theorem nullIndexEquiv_symm_some_some (d : ℕ) (i : Fin d) :
    (nullIndexEquiv d).symm (some (some i)) = i.succ.succ :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_transverse d i).symm

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Matrix
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

/-- The source matrix, reindexed and rotated into the physical frame. -/
def physicalMatrix {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)

@[simp] theorem physicalMatrix_zero (d : ℕ) :
    physicalMatrix (0 : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) = 0 := by
  simp [physicalMatrix]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Background
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ContDiff

def physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  ‖OAI.Analysis.Calculus.Current.phi (physicalToNullCurrentPoint d x).2‖ ^ 2

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_RankOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix

def physicalVector {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) : Fin (d + 2) → Quaternion ℝ :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ (v ∘ nullIndexEquiv d)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Vector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

@[simp] theorem physicalVector_zero (d : ℕ) :
    physicalVector (0 : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) = 0 := by
  simp [physicalVector]

end OAI.Analysis.PDE.Concentration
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

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

def physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  rotatedCurrent (nullRotation d) (nullIndexedCurrent
    (fun q => latticeRegularizedCurrent R h a κ cR cI v q.1 q.2))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Periodicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

/-- Negative physical spatial translation, as used by convolution. -/
def physicalSpatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm
    (fun p => if p.2 = 0 then Fin.cases 0 (fun j => -y (finSuccEquiv d j)) p.1 else 0)

@[simp] theorem physicalSpatialTranslate_time {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialTranslate y (0, 0) = 0 := rfl

@[simp] theorem physicalSpatialTranslate_spatial {d : ℕ}
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalSpatialTranslate y (j.succ, 0) = -y (finSuccEquiv d j) := rfl

@[simp] theorem physicalSpatialTranslate_imaginary {d : ℕ}
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    physicalSpatialTranslate y (i, α) = 0 := by
  change (if α = 0 then _ else 0) = 0
  simp [hα]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialSplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- The actual physical spatial coordinates split into real periodic and
complex transverse coordinates. The periodic lattice may be any full basis
of the real factor, including a rotated side-100 lattice. -/
def physicalSpatialSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (x + y) = OAI.Analysis.PDE.Green.physicalSpatialEquiv d x + OAI.Analysis.PDE.Green.physicalSpatialEquiv d y
      apply Prod.ext
      · ext i
        simp only [Prod.fst_add, Pi.add_apply, OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.add_apply]
      · simp only [Prod.snd_add, ← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x) = c • OAI.Analysis.PDE.Green.physicalSpatialEquiv d x
      apply Prod.ext
      · ext i
        change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).1 i = c * (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).1 i
        simp only [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.smul_apply, smul_eq_mul]
      · change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).2 = c • (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).2
        simp only [← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_smul]
  }

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_CapPhase
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

def capAxis {d : ℕ} (c : Fin d → ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 1 c)

def capTransverse {d : ℕ} (ξ : Space (d+1)) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i => ξ i.succ))

@[simp] theorem capAxis_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c 0 = 1 := rfl
@[simp] theorem capTransverse_zero {d : ℕ} (ξ : Space (d+1)) : capTransverse ξ 0 = 0 := rfl
@[simp] theorem capTransverse_succ {d : ℕ} (ξ : Space (d+1)) (i : Fin d) :
    capTransverse ξ i.succ = ξ i.succ := by simp [capTransverse]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Endpoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

structure FrequencyEndpoints (n : ℕ) (φ : Space n → ℂ) where
  twoConstant : ℝ
  criticalConstant : ℝ
  infinityConstant : ℝ
  two_pos : 0 < twoConstant
  critical_pos : 0 < criticalConstant
  infinity_pos : 0 < infinityConstant
  two : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f 2 volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2 (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal twoConstant * eLpNorm f 2 volume
  critical : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (criticalConstant * (1 + Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
  infinity : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → ∀ M : ℝ, 0 < M → (∀ x, ‖f x‖ ≤ M) →
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤
      (infinityConstant * h ^ (-((n:ℝ)-1)/2)) * M

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_High
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

def infinityInterpolationConstant (q p : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q))) ^ (1 / p)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_LocalSmoothingLowFrequencyCore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

def unweightedCutoff {n : ℕ} (χ : Space n → ℂ) (m : Space n → ℝ) (ξ : Space n) : ℂ :=
  (m ξ)⁻¹ • χ ξ

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_InverseJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def inverseFamily (Φ : Z × E → E) (t : Z) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x

def inverseJacobian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E :=
  fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1) (Φ p)

def inverseHessian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1)) (Φ p)

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_CombinedJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Second derivative of the composition of two inverse coordinate maps. -/
def composeInverseCurvature
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (J : E →L[ℝ] E) (K : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E).flip J).comp (B.comp J) +
    ((ContinuousLinearMap.compL ℝ E E E) A).comp K

@[simp] theorem composeInverseCurvature_apply
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (J : E →L[ℝ] E) (K : E →L[ℝ] E →L[ℝ] E) (v w : E) :
    composeInverseCurvature A B J K v w = B (J v) (J w) + A (K v w) := rfl

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

abbrev RealSlotCoordinates (d : ℕ) := Fin (d + 2) × Fin 3 → ℝ

/-- Change only the real spatial coordinates. Physical time and all complex
fiber coordinates remain fixed. The spatial map may encode a rotated lattice. -/
def spatialRealChange {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (p : Fin (d + 2) × Fin 3) : ℝ :=
  if p.2 = 0 then Fin.cases (x (0, 0)) (fun i => L (fun j => x (j.succ, 0)) i) p.1
  else x p

@[simp] theorem spatialRealChange_time {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : RealSlotCoordinates d) :
    spatialRealChange L x (0, 0) = x (0, 0) := by simp [spatialRealChange]

@[simp] theorem spatialRealChange_spatial {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 1)) :
    spatialRealChange L x (i.succ, 0) = L (fun j => x (j.succ, 0)) i := by
  simp [spatialRealChange]

@[simp] theorem spatialRealChange_other {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    spatialRealChange L x (i, α) = x (i, α) := by simp [spatialRealChange, hα]

def spatialRealLinearEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃ₗ[ℝ] RealSlotCoordinates d where
  toFun := spatialRealChange L
  invFun := spatialRealChange L.symm
  left_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  right_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  map_add' x y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => x (k.succ, 0) + y (k.succ, 0)) j =
          L (fun k => x (k.succ, 0)) j + L (fun k => y (k.succ, 0)) j
        exact congrFun (L.map_add (fun k => x (k.succ, 0)) (fun k => y (k.succ, 0))) j
    · simp [spatialRealChange, hα]
  map_smul' c x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => c * x (k.succ, 0)) j = c * L (fun k => x (k.succ, 0)) j
        exact congrFun (L.map_smul c (fun k => x (k.succ, 0))) j
    · simp [spatialRealChange, hα]

def spatialRealEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃L[ℝ] RealSlotCoordinates d :=
  (spatialRealLinearEquiv L).toContinuousLinearEquiv

def physicalLatticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).trans
    ((spatialRealEquiv L).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

/-- The manuscript's side-100 period map in an arbitrary fixed spatial frame.
The frame need not align with any coordinate axis of the energy calculation. -/
def sideHundredLattice {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  R.trans ((LinearEquiv.smulOfNeZero ℝ (Fin (d + 1) → ℝ) 100 (by norm_num)).toContinuousLinearEquiv)

@[simp] theorem sideHundredLattice_apply {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ) :
    sideHundredLattice R x = (100 : ℝ) • R x := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def spatialPiCoordinates (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm)

@[simp] theorem spatialPiCoordinates_apply {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 1)) :
    spatialPiCoordinates d y i = y (finSuccEquiv d i) := by
  simp [spatialPiCoordinates, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]

def spatialFramePi {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (spatialPiCoordinates d).symm.trans (R.trans (spatialPiCoordinates d))

@[simp] theorem spatialFramePi_apply {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : spatialFramePi R (spatialPiCoordinates d y) = spatialPiCoordinates d (R y) := by
  simp [spatialFramePi]

/-- The side-100 physical cell, in an arbitrary spatial frame, expressed
in the finite coordinates used by the Green identities. -/
def physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans
    ((physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))

@[simp] theorem physicalCellLatticeMap_apply {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x) =
      physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  simp [physicalCellLatticeMap]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FiberMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def spatialFiberChange {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : Fin n × Fin 3 → ℝ) (p : Fin n × Fin 3) : ℝ :=
  if p.2 = 0 then L (fun i => y (i, 0)) p.1 else y p

def spatialFiberLinearEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (Fin n × Fin 3 → ℝ) ≃ₗ[ℝ] (Fin n × Fin 3 → ℝ) where
  toFun := spatialFiberChange L
  invFun := spatialFiberChange L.symm
  left_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  right_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  map_add' y z := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_add (fun k => y (k, 0)) (fun k => z (k, 0))) i
    · simp [spatialFiberChange, hα]
  map_smul' r y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_smul r (fun k => y (k, 0))) i
    · simp [spatialFiberChange, hα]

def spatialFiberEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).trans
    ((spatialFiberLinearEquiv L).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).symm)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialLatticeCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

def spatialCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans ((spatialFiberEquiv L).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))

@[simp] theorem spatialCellLatticeMap_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (y : Fin (m + 1) → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (spatialCellLatticeMap c L y) =
      spatialFiberEquiv L ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) := by
  simp [spatialCellLatticeMap]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_AwayZeroExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology

def awayZeroBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℂ) where
  rIn := a / 4
  rOut := a / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def awayZeroCutoff (a : ℝ) (ha : 0 < a) (z : ℂ) : ℝ := 1 - awayZeroBump a ha z

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Remove only the irrelevant singular part `Y=0`, leaving the function
unchanged on a neighborhood of every point with `a≤|Y|`. -/
def awayZeroExtension (a : ℝ) (ha : 0 < a) (Y : E → ℂ) (f : E → F) : E → F :=
  fun x => awayZeroCutoff a ha (Y x) • f x

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Extension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

local instance physicalExtensionMatrixNormedAddCommGroup {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance physicalExtensionMatrixNormedSpace {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

def physicalNullHeight (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℂ :=
  (physicalToNullCurrentPoint d x).2 none

def extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalLatticeCurrent R h a κ cR cI v)

def extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalBackground d)

end OAI.Analysis.PDE.Concentration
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

/-- Forget the fourth real slot in every quaternionic coordinate. -/
def dropFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 where
  toFun x := WithLp.toLp 2 (fun i => x (i.1, i.2.castSucc))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

def dropFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 :=
  (dropFourthLinear m).toContinuousLinearMap

/-- The zero-fourth-slot section of `dropFourth`. -/
def insertFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun x := WithLp.toLp 2 (fun i => Fin.lastCases 0 (fun a => x (i.1, a)) i.2)
  map_add' x y := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b) + y (i, b)) a =
      Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a +
        Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => y (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c x := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => c * x (i, b)) a =
      c * Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]

def insertFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (insertFourthLinear m).toContinuousLinearMap

@[simp] theorem dropFourth_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) (a : Fin 3) :
    dropFourth m x (i, a) = x (i, a.castSucc) := rfl

@[simp] theorem insertFourth_castSucc (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) (a : Fin 3) :
    insertFourth m x (i, a.castSucc) = x (i, a) := by
  change Fin.lastCases 0 (fun a => x (i, a)) a.castSucc = x (i, a)
  exact Fin.lastCases_castSucc a

@[simp] theorem insertFourth_last (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) :
    insertFourth m x (i, Fin.last 3) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) 0 (fun a => x (i, a)) (Fin.last 3) = 0
  exact Fin.lastCases_last

@[simp] theorem dropFourth_insertFourth (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    dropFourth m (insertFourth m x) = x := by ext ⟨i, a⟩; simp

@[simp] theorem dropFourth_coordinate_castSucc (m : ℕ) (i : Fin m) (a : Fin 3) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a.castSucc)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a) := by
  ext ⟨j, b⟩
  simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]

@[simp] theorem dropFourth_coordinate_last (m : ℕ) (i : Fin m) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, Fin.last 3)) = 0 := by
  ext ⟨j, b⟩
  simp only [dropFourth_apply, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply, Prod.mk.injEq,
    Fin.castSucc_ne_last, and_false, ite_false, if_false, PiLp.zero_apply]

@[simp] theorem fourSlots_castSucc (a : Fin 3) : OAI.Analysis.Calculus.Quaternion.fourSlots a.castSucc = OAI.Analysis.Calculus.Quaternion.threeSlots a := by
  fin_cases a <;> rfl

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

def packetSpatialBasis {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
  (Pi.basisFun ℝ (Fin (d + 1))).map (sideHundredLattice (spatialFramePi R)).toLinearEquiv

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddingLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration

def fourthCoordinatesLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x (i, Fin.last 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fourthCoordinates (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] (Fin m → ℝ) :=
  (fourthCoordinatesLinear m).toContinuousLinearMap

def fourthInjectionLinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun d := WithLp.toLp 2 (fun i => Fin.lastCases (d i.1) (fun _ => 0) i.2)
  map_add' d e := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (d i + e i) (fun _ => 0) a =
      Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a +
        Fin.lastCases (motive := fun _ => ℝ) (e i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c d := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (c * d i) (fun _ => 0) a =
      c * Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]

def fourthInjection (m : ℕ) : (Fin m → ℝ) →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (fourthInjectionLinear m).toContinuousLinearMap

@[simp] theorem fourthCoordinates_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) :
    fourthCoordinates m x i = x (i, Fin.last 3) := rfl

@[simp] theorem fourthInjection_last (m : ℕ) (d : Fin m → ℝ) (i : Fin m) :
    fourthInjection m d (i, Fin.last 3) = d i := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) (Fin.last 3) = d i
  exact Fin.lastCases_last

@[simp] theorem fourthInjection_castSucc (m : ℕ) (d : Fin m → ℝ) (i : Fin m) (a : Fin 3) :
    fourthInjection m d (i, a.castSucc) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a.castSucc = 0
  exact Fin.lastCases_castSucc a

@[simp] theorem dropFourth_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    dropFourth m (fourthInjection m d) = 0 := by ext ⟨i,a⟩; simp

@[simp] theorem fourthCoordinates_insertFourth (m : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    fourthCoordinates m (insertFourth m y) = 0 := by
  ext i
  exact insertFourth_last m y i

@[simp] theorem fourthCoordinates_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    fourthCoordinates m (fourthInjection m d) = d := by
  ext i
  exact fourthInjection_last m d i

theorem insertFourth_dropFourth_add (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    insertFourth m (dropFourth m x) + fourthInjection m (fourthCoordinates m x) = x := by
  ext ⟨i,a⟩
  refine Fin.lastCases ?_ (fun a => ?_) a <;>
    simp only [PiLp.add_apply, insertFourth_last, fourthInjection_last,
      fourthCoordinates_apply, zero_add, insertFourth_castSucc, fourthInjection_castSucc,
      dropFourth_apply, add_zero]

def fourthSplit (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 × (Fin m → ℝ) where
  toFun x := (dropFourth m x, fourthCoordinates m x)
  invFun p := insertFourth m p.1 + fourthInjection m p.2
  left_inv := insertFourth_dropFourth_add m
  right_inv p := by
    apply Prod.ext
    · simp only [map_add, dropFourth_insertFourth, dropFourth_fourthInjection, add_zero]
    · simp only [map_add, fourthCoordinates_insertFourth, fourthCoordinates_fourthInjection, zero_add]
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := (dropFourth m).continuous.prodMk (fourthCoordinates m).continuous
  continuous_invFun := ((insertFourth m).continuous.comp continuous_fst).add
    ((fourthInjection m).continuous.comp continuous_snd)

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Add the fourth slots to the periodic, not the transverse, coordinates. -/
def paddedLatticeSplit (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] (P × (Fin m → ℝ)) × V :=
  (fourthSplit m).trans ((e.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ P V (Fin m → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ P).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ V (Fin m → ℝ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ P (Fin m → ℝ) V).symm)))

def paddedLatticeBasis (b : Basis ι ℝ P) : Basis (ι ⊕ Fin m) ℝ (P × (Fin m → ℝ)) :=
  b.prod (Pi.basisFun ℝ (Fin m))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PeriodicDirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder

/-- Fixed-fiber data for the manuscript's periodic quaternionic Dirichlet
theorem. Only the transverse closure is compact; no compactness of the
lifted periodic domain is imposed. -/
structure PeriodicQuaternionicData {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  dimension : 1 ≤ m
  defining : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  background : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  density : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  transverse : Set V
  compact : IsCompact transverse
  bounded : ∀ x, defining x ≤ 0 → (e x).2 ∈ transverse
  defining_smooth : ContDiff ℝ ∞ defining
  background_smooth : ContDiff ℝ ∞ background
  density_smooth : ContDiff ℝ ∞ density
  defining_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b defining
  background_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b background
  density_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b density
  regular : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0
  defining_positive : ∀ x, defining x ≤ 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots defining x)).PosDef
  background_nonnegative : ∀ x, defining x ≤ 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x)).PosSemidef
  background_degenerate : ∀ x, defining x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x) = 0
  density_positive : ∀ x, defining x ≤ 0 → 0 < density x

/-- A genuine smooth solution, not an assumed estimate. Global spatial
smoothness merely chooses an extension of the smooth germ near the closed
fiber; it asserts no smoothness across a time-parameter endpoint. -/
structure PeriodicQuaternionicSolution {m s : ℕ} {slots : Fin s → Quaternion ℝ}
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData slots e b) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  smooth : ContDiff ℝ ∞ u
  periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u
  boundary : ∀ x, D.defining x = 0 → u x = 0
  admissible : ∀ x, D.defining x < 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x)).PosDef
  equation : ∀ x, D.defining x < 0 →
    OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x) = D.density x

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_HolderPullback
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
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

def holderIsometricPullbackValue (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous ⟨g, hg.continuous⟩)
    (fun x y => by
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ ‖f‖ * (dist x y) ^ α
      rw [← hg.dist_eq x y]
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))

def holderIsometricPullback (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g) :
    OAI.Analysis.Normed.Function.Holder.HolderMap Y F α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  LinearMap.mkContinuous {
    toFun := holderIsometricPullbackValue hα g hg
    map_add' := by
      intro f f'
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl
    map_smul' := by
      intro c f
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl } 1 (by
    intro f
    simp only [one_mul]
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
    · intro x
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
    · intro x y
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
      simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))

@[simp] theorem holderIsometricPullback_apply (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderIsometricPullback hα g hg f) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_LowerHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Lower-order Hölder bounds used by the localized equation. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

theorem holder_of_bounded_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hu : ∀ x, ‖f x‖ ≤ U)
    (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ∀ x y, ‖f x - f y‖ ≤ (L + 2 * U) * ‖x - y‖ ^ α := by
  intro x y
  by_cases hd : ‖x - y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x - y)) hd hα1
    calc
      _ ≤ L * ‖x - y‖ := hl x y
      _ ≤ L * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hp hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x - f y‖ ≤ 2 * U := (norm_sub_le _ _).trans (by linarith [hu x, hu y])
    calc
      _ ≤ 2 * U := hb
      _ ≤ 2 * U * ‖x - y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_BanachData
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply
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

def supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    Submodule ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]

abbrev SupportedHolder (m : ℕ) (α R : ℝ) := ↥(supportedHolderSubmodule m α R)

namespace SupportedHolder

variable {m : ℕ} {α R : ℝ}

def value (f : SupportedHolder m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val

@[simp] theorem value_add (f g : SupportedHolder m α R) : SupportedHolder.value (f + g) = SupportedHolder.value f + SupportedHolder.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : SupportedHolder m α R) : SupportedHolder.value (c • f) = c • SupportedHolder.value f := rfl

end SupportedHolder

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply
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

def holderEvaluate (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) (v : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.apply ℝ F v) A

omit [FiniteDimensional ℝ E] in
@[simp] theorem value_holderEvaluate (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) (v : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEvaluate A v) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x v := rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Holder
attribute [-simp] _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative recovery of the missing pure-normal third derivative.
The recovered field is a genuine Hölder extension of the derivative of
the smooth solution, not an independently postulated normal jet. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {X : Type*} [MetricSpace X] {α : ℝ}

def scalarHolderMul (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.lsmul ℝ ℝ) f g

@[simp] theorem value_scalarHolderMul (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (scalarHolderMul hα f g) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x * OAI.Analysis.Normed.Function.Holder.HolderMap.value g x := rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_MatrixTransport
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local instance matrixTransportINormedGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance matrixTransportINormedSpace_rc5eb5d_1 : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance matrixTransportJNormedGroup : NormedAddCommGroup (Matrix J J ℝ) :=
  inferInstanceAs (NormedAddCommGroup (J → J → ℝ))
local instance matrixTransportJNormedSpace : NormedSpace ℝ (Matrix J J ℝ) :=
  inferInstanceAs (NormedSpace ℝ (J → J → ℝ))

def matrixReindexLinear (e : I ≃ J) : Matrix J J ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun A i j := A (e i) (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance matrixTransportMapNormedGroup_rc5eb5d_1 :
    NormedAddCommGroup (Matrix J J ℝ →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((J → J → ℝ) →L[ℝ] (I → I → ℝ)))
omit [DecidableEq I] [DecidableEq J] in
theorem norm_matrixReindex_le (e : I ≃ J) (A : Matrix J J ℝ) :
    ‖matrixReindexLinear e A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A

def matrixReindexCLM (e : I ≃ J) : Matrix J J ℝ →L[ℝ] Matrix I I ℝ :=
  (matrixReindexLinear e).mkContinuous 1 (fun A ↦ by simpa using norm_matrixReindex_le e A)

/-- Transport both the argument and the coefficient indices. This preserves
the C^α norm bound used by the small-perturbation inverse. -/
def coefficientReindex {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ I) (Matrix I I ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixReindexCLM e)
    (OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (coordinateReindex e) (coordinateReindex e).isometry A)

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem coefficientReindex_apply {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α)
    (x : EuclideanSpace ℝ I) (i j : I) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficientReindex hα e A) x i j =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value A (coordinateReindex e x) (e i) (e j) := rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_LatticeJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance latticeJetsDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance latticeJetsDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance latticeJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance latticeJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Interpolation
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

/-- The elementary interpolation estimate between a uniform bound and an
α-Hölder bound, retaining the small uniform norm explicitly. -/
theorem half_holder_bound {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith

namespace HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}

theorem value_half_holder (f : HolderMap X F α) :
    ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤
      Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply half_holder_bound (HolderMap.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (HolderMap.value f).norm_coe_le_norm x
    have hy := (HolderMap.value f).norm_coe_le_norm y
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  · exact HolderMap.norm_sub_le f

def lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) : HolderMap X F (α / 2) :=
  HolderMap.ofBounded (by positivity) (HolderMap.value f) (HolderMap.value_half_holder f)

@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) :
    HolderMap.value (HolderMap.lowerHalf hα f) = HolderMap.value f := rfl

end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderCompactLimit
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

/-- Lower the Hölder exponent without changing the function or either
of its genuine derivative fields. -/
def lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2), u.property⟩

@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.value (C2Holder.lowerHalf hα u) = C2Holder.value u := rfl

@[simp] theorem firstDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (C2Holder.lowerHalf hα u) = C2Holder.firstDerivative u := rfl

@[simp] theorem secondDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (C2Holder.lowerHalf hα u) = C2Holder.secondDerivative u := rfl

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Dirichlet_ParameterBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Schauder.latticeJetsDualGroup OAI.Analysis.PDE.Schauder.latticeJetsDualSpace
  OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_2 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_2 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.Fourier.WavePackets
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

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- A genuine smooth family of periodic domain diffeomorphisms near the
identity. This data records only geometry, not any regularity conclusion. -/
structure PeriodicDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : Z × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : Z, ‖t‖ < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : Z × E ↦ ParameterDeformation.inverseFamily map p.1 p.2) {p | ‖p.1‖ < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FlowCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {Z T E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def flowPullback (Φ : T × E → E) (f : Z × E → F) (p : (Z × T) × E) : F :=
  f (p.1.1, Φ (p.1.2,p.2))

def flowJacobian (Φ : T × E → E) (J : Z × E → E →L[ℝ] E)
    (p : (Z × T) × E) : E →L[ℝ] E :=
  (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2)).comp (flowPullback Φ J p)

def flowCurvature (Φ : T × E → E) (J : Z × E → E →L[ℝ] E)
    (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (p : (Z × T) × E) : E →L[ℝ] E →L[ℝ] E :=
  composeInverseCurvature (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2))
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian Φ (p.1.2,p.2)) (flowPullback Φ J p) (flowPullback Φ K p)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Logarithmic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable local instance instMeasureSpaceUnitAddCircle_solutions_6 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Calculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

abbrev CylinderSpace := EuclideanSpace ℝ (Fin 3)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ActualEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise

def physicalEnergyAnnulus (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :=
  {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4}

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EnergyCoordinates
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green InnerProductSpace Laplacian Set
open scoped ContDiff

/-- Identification of the three physical time coordinates with the energy
construction's one-row time block. -/
noncomputable def cylinderEnergyEquiv : CylinderSpace ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin 3) (Fin 1)).symm

@[simp] theorem cylinderEnergyEquiv_apply (x : CylinderSpace) (i : Fin 1) (j : Fin 3) :
    cylinderEnergyEquiv x (i, j) = x j := rfl

end OAI.Analysis.PDE.Concentration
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

/-- The actual change from one physical fiber to another, through the
fixed parameter ball. Real periodic coordinates are left untouched. -/
def physicalFiberTransport {d : ℕ} (a : ℝ) (τ₀ τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ := OAI.Analysis.Calculus.Current.physicalFiberInverse a τ (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddedTrivialization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

def paddedPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) × (Option (Fin d) → ℂ) :=
  paddedLatticeSplit (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d)

def paddedPhysicalDefining (d : ℕ) (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (paddedPhysicalSplit d x).2

/-- The exact moving-fiber chart in the four-slot coordinates used by
Dirichlet continuation. It fixes both the physical and dummy periodic factors. -/
def paddedPhysicalTransport (d : ℕ) (a : ℝ) (τ₀ τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  (paddedPhysicalSplit d).symm ((paddedPhysicalSplit d x).1,
    physicalFiberTransport a τ₀ τ (paddedPhysicalSplit d x).2)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_TransportJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

def physicalTransportJ (d : ℕ) (a : ℝ) (τ₀ : ℂ)
    (p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  fderiv ℝ (paddedPhysicalTransport d a p.1 τ₀) (paddedPhysicalTransport d a τ₀ p.1 p.2)

def physicalTransportK (d : ℕ) (a : ℝ) (τ₀ : ℂ)
    (p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a p.1 τ₀)) (paddedPhysicalTransport d a τ₀ p.1 p.2)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_TransportExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

def packetTransportJ (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  physicalTransportJ d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)

def packetTransportK (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  physicalTransportK d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PulledCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

def pullPhysicalCoefficient (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) : F :=
  f (p.1, paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)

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

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

def packetPaddedEmbedding (n : ℕ) (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 := OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 p.1 (dropFourth (n + 2) p.2)

def packetPaddedBackground (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) : ℝ :=
  lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (packetPaddedEmbedding n p)

def packetPaddedSource {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) : ℝ :=
  lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (packetPaddedEmbedding n p) 0 0).re

def packetPaddedBackgroundHessian (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => packetPaddedBackground n a ha lam (p.1,x))) p.2

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddedSmoothFamilyBarriers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "T" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4
local notation "P" => (Fin (d+1) → ℝ) × (Fin (d+1) → ℝ)

/-- Exact data describing the physical closed fiber. The defining function
may be any smooth global extension of the literal rational germ. -/
structure PaddedPhysicalDataAt {b : Basis ι ℝ P} (a : ℝ) (z : T)
    (B F : T × E → ℝ)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b) : Prop where
  closed : ∀ x, D.defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0
  defining_germ : ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
    D.defining =ᶠ[𝓝 x] paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z)
  background : D.background = fun x => B (z,x)
  density : D.density = fun x => F (z,x)

end OAI.Analysis.Fourier.WavePackets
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
local instance uniformClassicalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance uniformClassicalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end


