-- Prove2me | Definitions.hex_71.hex_53.Def_OAIQ556U000
-- name    : OAIQ556U000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T01:29:09.019924+00:00
-- url     : https://prove2.me/theorems/715393a8-6ebe-5468-b31c-443842e43155
-- title:
--   Definitions bundle OAIQ556U000 of the split of OpenAI, The logarithmic exponent of finite Fourier transforms (result families 130 and 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of finite Fourier transforms (result families 130 and 379)*, OpenAI Math Release, November 24, 2026, result family 130, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 984 declarations of OpenAI's Lean: 599 definitions, 38 inductive types or structures, 15 instances and 332 theorems. The definitions and types are `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.intervalPrimes`, `OAI.Erdos970.ErdosPrimeInputs.PrimeCountAbel.logarithmicIntegral`, `OAI.ExactFourier.CoefficientTime.truncMatrix`, `OAI.LinearAlgebra.FiniteFourier.AdditiveWord`, `OAI.LinearAlgebra.FiniteFourier.Address`, `OAI.LinearAlgebra.FiniteFourier.AtTwoCost.rate`, `OAI.LinearAlgebra.FiniteFourier.AtTwoCost.sectorWidth`, `OAI.LinearAlgebra.FiniteFourier.AtTwoCost.wordConstant`, `OAI.LinearAlgebra.FiniteFourier.AtTwoPackedCircuits`, `OAI.LinearAlgebra.FiniteFourier.AuxiliarySlice`, `OAI.LinearAlgebra.FiniteFourier.AuxiliarySlice.chart`, `OAI.LinearAlgebra.FiniteFourier.AuxiliarySlice.finChart`, `OAI.LinearAlgebra.FiniteFourier.Available`, `OAI.LinearAlgebra.FiniteFourier.BinaryGate.mapCoeff`, `OAI.LinearAlgebra.FiniteFourier.BinaryGate.rewire`, `OAI.LinearAlgebra.FiniteFourier.BitCuts`, `OAI.LinearAlgebra.FiniteFourier.BitLabel`, `OAI.LinearAlgebra.FiniteFourier.BitLetter`, `OAI.LinearAlgebra.FiniteFourier.BitRecord`, `OAI.LinearAlgebra.FiniteFourier.BitRectangle`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.AuxSpace`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.LabelCharts`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.RowAddress`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.Space`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.axisFibers`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.halfChart`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.labelCharts`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.queryChart`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.sourceSlice`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.targetSlice`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.targetSpan`, `OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.transfer`, `OAI.LinearAlgebra.FiniteFourier.BoundedDiagonalReduction`, `OAI.LinearAlgebra.FiniteFourier.BoundedGridTensorEstimate`, `OAI.LinearAlgebra.FiniteFourier.ChargedRectangle`, `OAI.LinearAlgebra.FiniteFourier.ChargedSupport`, `OAI.LinearAlgebra.FiniteFourier.Circuit.DenominatorsIn`, `OAI.LinearAlgebra.FiniteFourier.Circuit.alignOutputs`, `OAI.LinearAlgebra.FiniteFourier.Circuit.mapCoeff` and 597 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_ArithmeticSpecialization`, `FiniteFourier_AtTwoCost_AtTwoCost`, `FiniteFourier_AtTwoCost_AtTwoPackedTransformCost`, `FiniteFourier_AtTwoPrimeBlockBasis`, `FiniteFourier_AtTwoPrimeFourierBasis`, `FiniteFourier_AtTwoPrimePeriods`, `FiniteFourier_BorrowedComposition`, `FiniteFourier_BoundedEliminationInduction`, `FiniteFourier_Bounds`, `FiniteFourier_CharacterBasis`, `FiniteFourier_Circuit`, `FiniteFourier_CircuitComposition`, `FiniteFourier_CircuitParallel`, `FiniteFourier_CircuitReindex`, `FiniteFourier_ConvolutionAtTwoPrimes`, `FiniteFourier_ConvolutionAtTwoProgression`, `FiniteFourier_ConvolutionBezout`, `FiniteFourier_ConvolutionBound`, `FiniteFourier_ConvolutionCost`, `FiniteFourier_ConvolutionDescentBound`, `FiniteFourier_ConvolutionDyadicCutoff`, `FiniteFourier_ConvolutionDyadicPacking`, `FiniteFourier_ConvolutionDyadicProgressions`, `FiniteFourier_ConvolutionEnvelope`, `FiniteFourier_ConvolutionGrid_AtTwoGridPacking`, `FiniteFourier_ConvolutionGrid_AtTwoGridProduct`, `FiniteFourier_ConvolutionGrid_AtTwoJetPowerBasis`, `FiniteFourier_ConvolutionGrid_AtTwoPrimeGridCircuit`, `FiniteFourier_ConvolutionGrid_JetOccupiedGridCircuit`, `FiniteFourier_ConvolutionGrid_PackedAssemblyProduct`, `FiniteFourier_ConvolutionJet`, `FiniteFourier_ConvolutionJetCircuit`, `FiniteFourier_ConvolutionJetCircuitDescent`, `FiniteFourier_ConvolutionJetCyclotomic`, `FiniteFourier_ConvolutionJetPackingCircuit`, `FiniteFourier_ConvolutionJetQuadratic`, `FiniteFourier_ConvolutionJetReadout`, `FiniteFourier_ConvolutionOddRootOrder`, `FiniteFourier_ConvolutionPacking`, `FiniteFourier_ConvolutionPrimeColoring`, `FiniteFourier_ConvolutionPrimes`, `FiniteFourier_ConvolutionRecurrence`, `FiniteFourier_ConvolutionRootOrders`, `FiniteFourier_ConvolutionShiftedPrimes`, `FiniteFourier_ConvolutionSmoothPacking`, `FiniteFourier_Cyclic`, `FiniteFourier_CyclicEigenbasis`, `FiniteFourier_CyclicOrbitBasis`, `FiniteFourier_Deformation_AtTwoBlockProduct`, `FiniteFourier_Deformation_AtTwoEndpointCost`, `FiniteFourier_Deformation_AtTwoEndpointSplit`, `FiniteFourier_Deformation_AtTwoEndpointTransport`, `FiniteFourier_Deformation_AtTwoPackedBlockProduct`, `FiniteFourier_Deformation_AtTwoPrimeAxis`, `FiniteFourier_Deformation_AtTwoPrimeCRT`, `FiniteFourier_Deformation_AtTwoPrimeCoefficients`, `FiniteFourier_Deformation_AtTwoPrimeConversionWord`, `FiniteFourier_Deformation_AtTwoPrimeDecomposition`, `FiniteFourier_Deformation_AtTwoPrimeFactor`, `FiniteFourier_Deformation_AtTwoPrimeFrequency`, `FiniteFourier_Deformation_AtTwoPrimeMatrix`, `FiniteFourier_Deformation_AtTwoPrimePresentation`, `FiniteFourier_Deformation_AtTwoPrimeRawFourier`, `FiniteFourier_Deformation_AtTwoPrimeResidual`, `FiniteFourier_Deformation_ConvolutionBinomialIso`, `FiniteFourier_Deformation_ConvolutionCyclotomicNodes`, `FiniteFourier_Deformation_ConvolutionDeformation`, `FiniteFourier_Deformation_ConvolutionDeformationBlock`, `FiniteFourier_Deformation_ConvolutionDeformationSplit`, `FiniteFourier_Deformation_ConvolutionDeformationTransport`, `FiniteFourier_Deformation_ConvolutionPrimeQuadratic`, `FiniteFourier_Deformation_ConvolutionQuadraticIso`, `FiniteFourier_Deformation_DyadicDeformation`, `FiniteFourier_Deformation_DyadicDeformationCircuits`, `FiniteFourier_Deformation_DyadicDeformationProduct`, `FiniteFourier_Deformation_DyadicDeformationStages`, `FiniteFourier_Deformation_DyadicDeformationTaylor`, `FiniteFourier_Deformation_DyadicDeformationTransport`, `FiniteFourier_Deformation_DyadicPrimeAxis`, `FiniteFourier_Deformation_DyadicPrimeCoordinates`, `FiniteFourier_Deformation_DyadicPrimePresentation`, `FiniteFourier_Deformation_DyadicPrimeWordLift`, `FiniteFourier_Deformation_DyadicPrimeWordMatrix`, `FiniteFourier_Deformation_DyadicPrimeWordMix`, `FiniteFourier_DenominatorPrimes`, `FiniteFourier_DiagonalShear`, `FiniteFourier_DyadicCoefficientTower_DyadicCoefficientsAxis`, `FiniteFourier_DyadicCoefficientTower_DyadicCoefficientsBasis`, `FiniteFourier_DyadicCoefficients`, `FiniteFourier_DyadicCoefficientsPacking`, `FiniteFourier_DyadicFourierNewton`, `FiniteFourier_DyadicPrimeOrbit`, `FiniteFourier_DyadicPrimeWordReindex`, `FiniteFourier_DyadicTransformCost`, `FiniteFourier_ExtensionCircuit`, `FiniteFourier_ExtensionProduct`, `FiniteFourier_FiberSynchronization`, `FiniteFourier_FixedConvolution`, `FiniteFourier_FourierSectors`, `FiniteFourier_FractionFreeWires`, `FiniteFourier_GeometricMatrix`, `FiniteFourier_GeometricNewton`, `FiniteFourier_GoodGrid`, `FiniteFourier_GridAssembly`, `FiniteFourier_GridFactor`, `FiniteFourier_GridInputs`, `FiniteFourier_GridPartition`, `FiniteFourier_GridUpperStatement`, `FiniteFourier_GroupGrid`, `FiniteFourier_IntegralGridInputs`, `FiniteFourier_IntegralProgramBuilder`, `FiniteFourier_IntegralTensorRecovery`, `FiniteFourier_JetAssembly_JetOpenAssemblyCost`, `FiniteFourier_JetOpenAssembly`, `FiniteFourier_JetOpenAssemblyBasis`, `FiniteFourier_JetOpenAssemblyCoordinates`, `FiniteFourier_JetOpenAssemblyLift`, `FiniteFourier_JetOpenAssemblyMatrix`, `FiniteFourier_JetOpenAssemblyPacking`, `FiniteFourier_JetOpenAssemblyScale`, `FiniteFourier_JetOpenAssemblyTransforms`, `FiniteFourier_JetReduction_ConvolutionJetReduction`, `FiniteFourier_JetReduction_ConvolutionJetReductionCircuit`, `FiniteFourier_LayerSynchronization`, `FiniteFourier_OccupiedAxes`, `FiniteFourier_OccupiedWord`, `FiniteFourier_OpenConvolution`, `FiniteFourier_OpenConvolutionBilinear`, `FiniteFourier_OpenConvolutionClear`, `FiniteFourier_OpenConvolution_OpenConvolutionBaseChange`, `FiniteFourier_PackedDescent`, `FiniteFourier_PackedParameters`, `FiniteFourier_PackedReduction`, `FiniteFourier_PackedWidthCost`, `FiniteFourier_PrimeAuxiliarySlice`, `FiniteFourier_PrimeAxisAction`, `FiniteFourier_PrimeAxisCosets`, `FiniteFourier_PrimeAxisEigenspace`, `FiniteFourier_PrimeAxisFiber`, `FiniteFourier_PrimeAxisMonomials`, `FiniteFourier_PrimeAxisUnit`, `FiniteFourier_PrimeBatch`, `FiniteFourier_PrimeBatchParameters`, `FiniteFourier_PrimeBitLetter`, `FiniteFourier_PrimeBitRectangles`, `FiniteFourier_PrimeClockShift`, `FiniteFourier_PrimeCoefficientRing`, `FiniteFourier_PrimeCommonCoordinates`, `FiniteFourier_PrimeCommonCostPhase`, `FiniteFourier_PrimeCommonCostRouting`, `FiniteFourier_PrimeCommonKernel`, `FiniteFourier_PrimeCommonQuery`, `FiniteFourier_PrimeCommonSplit`, `FiniteFourier_PrimeCyclotomicExtension`, `FiniteFourier_PrimeCyclotomicRepair`, `FiniteFourier_PrimeDigits`, `FiniteFourier_PrimeEndpointAuxiliary`, `FiniteFourier_PrimeEndpointColumnPairs`, `FiniteFourier_PrimeEndpointFactor`, `FiniteFourier_PrimeEndpointGeometry`, `FiniteFourier_PrimeEndpointLabel`, `FiniteFourier_PrimeEndpointLabelCoordinates`, `FiniteFourier_PrimeEndpointPairCost`, `FiniteFourier_PrimeEndpointPrograms`, `FiniteFourier_PrimeEndpointSplit`, `FiniteFourier_PrimeFixedRepair`, `FiniteFourier_PrimeFixedWidth`, `FiniteFourier_PrimeFourierSectors_FourierSectorGenerators`, `FiniteFourier_PrimeFourierSectors_FourierSectorPadding`, `FiniteFourier_PrimeHermiteCost`, `FiniteFourier_PrimeHermiteLabel`, `FiniteFourier_PrimeHermiteOps`, `FiniteFourier_PrimeHermiteRows`, `FiniteFourier_PrimeJetPacking_AtTwoPackedAxes`, `FiniteFourier_PrimeJetPacking_DyadicPackedAssemblyCost`, `FiniteFourier_PrimeKernel`, `FiniteFourier_PrimeKernelUniform`, `FiniteFourier_PrimeOrdinaryPencil`, `FiniteFourier_PrimePencilCoefficients`, `FiniteFourier_PrimePredictor`, `FiniteFourier_PrimeQuery`, `FiniteFourier_PrimeQueryProduct`, `FiniteFourier_PrimeQueryTuple`, `FiniteFourier_PrimeRectangleCharged`, `FiniteFourier_PrimeRectangleCrossCoordinates`, `FiniteFourier_PrimeRectangleEndpointFactor`, `FiniteFourier_PrimeRectangleGeometry`, `FiniteFourier_PrimeRectanglePairing`, `FiniteFourier_PrimeRectanglePencilAction`, `FiniteFourier_PrimeRectangleSpecialize`, `FiniteFourier_PrimeRectangleSystem`, `FiniteFourier_PrimeRectangleTransfer`, `FiniteFourier_PrimeRectangleWeights`, `FiniteFourier_PrimeRepair`, `FiniteFourier_PrimeRepairProgram`, `FiniteFourier_PrimeRepairVandermonde`, `FiniteFourier_PrimeRoutedCancellation`, `FiniteFourier_PrimeRoutedCharged`, `FiniteFourier_PrimeRoutedConstant`, `FiniteFourier_PrimeRoutedFree`, `FiniteFourier_PrimeRoutedPadding`, `FiniteFourier_PrimeRoutedPieces`, `FiniteFourier_PrimeRoutedUniform`, `FiniteFourier_PrimeRoutingGram`, `FiniteFourier_PrimeRoutingPolynomial`, `FiniteFourier_PrimeSpectralCost`, `FiniteFourier_PrimeSpectrumEquiv`, `FiniteFourier_PrimeSpectrumQueries`, `FiniteFourier_PrimeStrictSaving`, `FiniteFourier_PrimeTemplate`, `FiniteFourier_PrimeTemplateProgram_PrimeRoutedBlocks`, `FiniteFourier_PrimeWindow`, `FiniteFourier_PrimeWindowHoeffding`, `FiniteFourier_PrimeWindowPencil`, `FiniteFourier_PrimeWindowRepair`, `FiniteFourier_PrimeWindowRows`, `FiniteFourier_PrimeWindowSize`, `FiniteFourier_ProtectedBinaryWord`, `FiniteFourier_ProtectedCyclotomicRoots`, `FiniteFourier_ProtectedRationals`, `FiniteFourier_QuadraticPeriods`, `FiniteFourier_RadixButterfly`, `FiniteFourier_RadixFourier`, `FiniteFourier_ReadoutAlignment`, `FiniteFourier_RingTernaryWord`, `FiniteFourier_ScalarDescent`, `FiniteFourier_ShearLayer`, `FiniteFourier_SynchronizedKernel`, `FiniteFourier_TaylorShiftCircuit`, `FiniteFourier_TaylorShiftPolynomial`, `FiniteFourier_TensorGrouping`, `FiniteFourier_TernaryCycleFourier`, `FiniteFourier_TernaryShearIsolation`, `FiniteFourier_ToeplitzCirculant`, `FiniteFourier_ToeplitzWorkspace`, `FiniteFourier_Transform`, `FiniteFourier_TriangularToeplitzWord`, `FiniteFourier_Upper`, `FiniteFourier_WorkingCapacity`, `FiniteFourier_WorkingGridWord`, `FiniteFourier_WorkingGroup`, `FiniteFourier_WorkingLengths`, `FiniteFourier_WorkingPrimes`, `FiniteFourier_WorkingShortWord`, `FourierCircuit_PortMatrices`, `FourierCircuit_Triangular`, `Jacobsthal_Primes_IntervalPrimesDefinition`, `Jacobsthal_Primes_PrimeIntervalFlags`, `MatrixMultiplication_Arithmetic_Complexity`, `MatrixMultiplication_Arithmetic_Programs`, `MatrixMultiplication_Model`, `SpectralBooks_BorderCircuit`, `SpectralBooks_FormalCircuit`, `TotientAsymptotic_UniformPrimePairBound`.
--
--   **Imports.** It imports the published bundle `Def_FiniteFourierExponent`.
--
--   **Imported by** (directly, in this split): the statements `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz`, `OAI.LinearAlgebra.FiniteFourier.integralCircuitInputs`, `OAI.LinearAlgebra.FiniteFourier.integralShearBound` and `OAI.TotientAsymptotic.uniform_prime_pair_bound`; the proofs of `OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper`, `OAI.LinearAlgebra.FiniteFourier.integralCircuitInputs` and `OAI.LinearAlgebra.FiniteFourier.integralShearBound`.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms (result families 130 and 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 130; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Basic
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent

section
-- module Solutions.OAIQ556U.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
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
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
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
-- module Solutions.OAIQ556U.FiniteFourier_Circuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted binary linear circuits

Inputs and earlier registers may be reused. Each gate computes one linear combination
of two available scalars. Output wires have free scaling, and zero outputs are free.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Existence

variable {K I O : Type*} [Semiring K]

/-- A row obtainable from the current registers by a free readout. -/
def HasRow {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = (f x)

end Existence

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitComposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and shared inputs for binary linear circuits

Readouts, including zero readouts, can be substituted into later gates.
The old registers remain available throughout the simulation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P : Type*}

section Semiring

variable [Semiring K]

/-- A freely readable scalar-valued function of the inputs. -/
def Available {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = f x

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free reindexing and diagonal scalings

A scaled input can be absorbed into the coefficient of each incident wire. A scaled
output uses the circuit's free readout. In particular a change of order on either
index and multiplication of any input or output by a unit preserve complexity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

/-- Substitute a scaled wire at both sources of a gate. -/
def BinaryGate.rewire (g : BinaryGate K W) (f : W → K × W') : BinaryGate K W' where
  left := (f g.left).2
  right := (f g.right).2
  leftCoeff := g.leftCoeff * (f g.left).1
  rightCoeff := g.rightCoeff * (f g.right).1

/-- Substitute at the source of a free readout and multiply its coefficient. -/
def Readout.rewire (r : Readout K W) (z : K) (f : W → K × W') : Readout K W' :=
  match r with
  | .zero => .zero
  | .scaled c w => .scaled (z * c * (f w).1) (f w).2

/-- A substitution on inputs acts identically on internal state wires. -/
def Program.wireMap {r : ℕ} (f : I → K × I') : I ⊕ Fin r → K × (I' ⊕ Fin r)
  | .inl i => ((f i).1, .inl (f i).2)
  | .inr j => (1, .inr j)

/-- Relabel and scale input wires, at identical gate count. -/
def Program.rewire (f : I → K × I') : {r : ℕ} → Program K I r → Program K I' r
  | _, .nil => .nil
  | _, .step p g => .step (p.rewire f) (g.rewire (wireMap f))

/-- A circuit with relabeled, scaled inputs and relabeled, scaled outputs. -/
def Circuit.rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O) :
    Circuit K I' O' s where
  program := p.program.rewire f
  output o := (p.output (g o).2).rewire (g o).1 (Program.wireMap f)

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.MatrixMultiplication_Model
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

inductive Gate (F Input Register : Type*) where
  | constant : F → Gate F Input Register
  | input : Input → Gate F Input Register
  | add : Register → Register → Gate F Input Register
  | sub : Register → Register → Gate F Input Register
  | mul : Register → Register → Gate F Input Register

namespace Gate

variable {F Input Register : Type*}

def cost : Gate F Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

def eval [Field F] (inputs : Input → F) (registers : Register → F) :
    Gate F Input Register → F
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

end Gate

inductive Program (F Input : Type*) : ℕ → Type _ where
  | nil : Program F Input 0
  | step {r : ℕ} : Program F Input r → Gate F Input (Fin r) → Program F Input (r + 1)

namespace Program

variable {F Input : Type*}

def eval [Field F] : {r : ℕ} → Program F Input r → (Input → F) → Fin r → F
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

end Program

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ556U.MatrixMultiplication_Arithmetic_Complexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

namespace Program

variable {F Input : Type*}

@[simp] theorem eval_step_zero [Field F] {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) (inputs : Input → F) :
    (p.step g).eval inputs 0 = g.eval inputs (p.eval inputs) := rfl

@[simp] theorem eval_step_succ [Field F] {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) (inputs : Input → F) (i : Fin r) :
    (p.step g).eval inputs i.succ = p.eval inputs i := rfl

@[simp] theorem cost_step {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) : (p.step g).cost = p.cost + g.cost := rfl

end Program

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ556U.MatrixMultiplication_Arithmetic_Programs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

namespace Gate

variable {F : Type*} [Field F] {Input R S : Type*}

def mapRegister (f : R → S) : Gate F Input R → Gate F Input S
  | .constant z => .constant z
  | .input i => .input i
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)

omit [Field F] in
@[simp] theorem cost_mapRegister (g : Gate F Input R) (f : R → S) :
    (g.mapRegister f).cost = g.cost := by
  cases g <;> rfl

end Gate

namespace Program

variable {F : Type*} [Field F] {Input : Type*}

def oldIndex (r s : ℕ) (i : Fin r) : Fin (r + s) := ⟨s + i.val, by omega⟩

def newIndex (r s : ℕ) (i : Fin s) : Fin (r + s) := ⟨i.val, by omega⟩

@[simp] theorem oldIndex_zero (r : ℕ) (i : Fin r) : oldIndex r 0 i = i := by
  apply Fin.ext
  simp [oldIndex]

@[simp] theorem oldIndex_succ (r s : ℕ) (i : Fin r) :
    oldIndex r (s + 1) i = (oldIndex r s i).succ := by
  apply Fin.ext
  simp only [oldIndex, Fin.val_succ]
  omega

@[simp] theorem newIndex_zero (r s : ℕ) : newIndex r (s + 1) 0 = 0 := by
  apply Fin.ext
  rfl

@[simp] theorem newIndex_succ (r s : ℕ) (i : Fin s) :
    newIndex r (s + 1) i.succ = (newIndex r s i).succ := by
  apply Fin.ext
  rfl

def append {r : ℕ} (p : Program F Input r) : {s : ℕ} → Program F Input s → Program F Input (r + s)
  | 0, .nil => p
  | s + 1, .step q g => (p.append q).step (g.mapRegister (newIndex r s))

omit [Field F] in
@[simp] theorem cost_append {r s : ℕ} (p : Program F Input r) (q : Program F Input s) :
    (p.append q).cost = p.cost + q.cost := by
  induction q with
  | nil => simp [append, cost]
  | @step s q g ih => simp [append, ih, Nat.add_assoc]

end Program

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ556U.SpectralBooks_FormalCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formal polynomial semantics for division-free arithmetic circuits

Registers in the repository's straight-line programs can be interpreted in the
polynomial ring on the inputs. This distinguishes formal identities over a finite
field from equality of polynomial functions on its rational points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators
noncomputable section

variable {F I R : Type*} [CommRing F]

/-- The polynomial produced at one gate from the polynomials in its registers. -/
def gatePolynomial (g : Gate F I R) (v : R → MvPolynomial I F) : MvPolynomial I F :=
  g.casesOn (fun c => C c) (fun i => X i)
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- Formal polynomial in each register of a straight-line program. -/
def registerPolynomial : {r : ℕ} → Program F I r → Fin r → MvPolynomial I F
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gatePolynomial g (registerPolynomial p)) (registerPolynomial p)

@[simp] theorem registerPolynomial_zero {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    registerPolynomial (p.step g) 0 = gatePolynomial g (registerPolynomial p) := rfl

@[simp] theorem registerPolynomial_succ {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r))
    (i : Fin r) : registerPolynomial (p.step g) i.succ = registerPolynomial p i := rfl

theorem gatePolynomial_mapRegister {S : Type*} (f : R → S)
    (v : S → MvPolynomial I F) (g : Gate F I R) :
    gatePolynomial (g.mapRegister f) v = gatePolynomial g (v ∘ f) := by
  cases g <;> rfl

theorem registerPolynomial_append_new {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin s) :
    registerPolynomial (p.append q) (Program.newIndex r s i) = registerPolynomial q i := by
  induction q with
  | nil => exact i.elim0
  | @step s q g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.append, Program.newIndex_zero, registerPolynomial_zero,
        gatePolynomial_mapRegister]
      congr 1
      exact funext ih
    · simpa only [Program.append, Program.newIndex_succ, registerPolynomial_succ] using ih j

theorem registerPolynomial_append_old {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin r) :
    registerPolynomial (p.append q) (Program.oldIndex r s i) = registerPolynomial p i := by
  induction q with
  | nil => simp [Program.append]
  | @step s q g ih =>
    simpa only [Program.append, Program.oldIndex_succ, registerPolynomial_succ] using ih

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ArithmeticSpecialization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pinned arithmetic circuits

After specializing at a fixed input, the differential of every scalar gate takes
at most one binary linear gate. All output differentials share the same
straight-line program. The formal polynomials can have integral coefficients
and the evaluation field can have arbitrary characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

variable {R K I O : Type*} [CommRing R] [Fintype I]

section CommRing

variable [CommRing K]

/-- The row of the Jacobian for a single output polynomial at a chosen input. -/
noncomputable def derivativeRow (φ : R →+* K) (u : I → K) (p : MvPolynomial I R) (i : I) : K :=
  eval₂Hom φ u (pderiv i p)

noncomputable def differential (φ : R →+* K) (u : I → K) (p : MvPolynomial I R) (x : I → K) :
    K := ∑ i, derivativeRow φ u p i * x i

end CommRing

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GeometricMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric evaluation over a commutative ring -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]

/-- Evaluation at the nodes `1, q, ..., q^(a-1)` in the monomial basis. -/
def geometricMatrix (a : ℕ) (q : K) : Matrix (Fin a) (Fin a) K :=
  vandermonde (fun i ↦ q ^ i.val)

@[simp] theorem geometricMatrix_apply (a : ℕ) (q : K) (i j : Fin a) :
    geometricMatrix a q i j = q ^ (i.val * j.val) := by
  simp [geometricMatrix, vandermonde_apply, pow_mul]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzCirculant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a Toeplitz matrix with occupied temporary registers

Padding and truncation identify a Toeplitz matrix with a corner of a circulant.
The geometric Fourier transform diagonalizes this circulant. The four-update
identity composes additive maps while preserving arbitrary temporary values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]

/-- A square Toeplitz matrix is specified by its signed offset. -/
def toeplitzOfOffsets (a : ℕ) (c : ℤ → K) : Matrix (Fin a) (Fin a) K :=
  fun i j ↦ c ((i.val : ℤ) - j.val)

/-- A rectangular Toeplitz block with a signed displacement kernel. -/
def rectangularToeplitz (a e : ℕ) (c : ℤ → K) : Matrix (Fin a) (Fin e) K :=
  fun i j ↦ c ((i.val : ℤ) - j.val)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FourierCircuit_PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section
namespace ExactFourier
open scoped Kronecker

namespace Reindexed

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[simp] theorem symm_apply_apply
    {ι : Type fourierU1} {κ : Type fourierU2} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
  ext i j
  simp [Matrix.reindex_apply]

@[simp] theorem apply_symm_apply
    {ι : Type fourierU1} {κ : Type fourierU2} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    Matrix.reindex e e (Matrix.reindex e.symm e.symm A) = A := by
  ext i j
  simp [Matrix.reindex_apply]

end Reindexed

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQ556U.FourierCircuit_Triangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker

noncomputable def truncMatrix {R : Type*} [Semiring R] (t : ℕ)
    (F : PowerSeries R) : Matrix (Fin t) (Fin t) R :=
  fun a b => if b.val ≤ a.val then PowerSeries.coeff (a.val-b.val) F else 0

@[simp] theorem truncMatrix_one {R : Type*} [Semiring R] (t : ℕ) :
    truncMatrix t (1 : PowerSeries R) = 1 := by
  ext a b
  by_cases h : b.val ≤ a.val
  · simp only [truncMatrix, h, ite_true, if_true, PowerSeries.coeff_one, Matrix.one_apply]
    have hh : a.val-b.val = 0 ↔ a=b := by
      constructor
      · intro hh; exact Fin.ext (by omega)
      · intro hh; subst b; omega
    simp only [hh]
  · have hne : a ≠ b := by intro he; subst b; omega
    simp [truncMatrix, h, hne]

@[simp] theorem truncMatrix_zero {R : Type*} [Semiring R] (t : ℕ) :
    truncMatrix t (0 : PowerSeries R) = 0 := by
  ext a b
  simp [truncMatrix]

@[simp] theorem truncMatrix_add {R : Type*} [Semiring R] (t : ℕ)
    (F G : PowerSeries R) : truncMatrix t (F+G) = truncMatrix t F + truncMatrix t G := by
  ext a b
  by_cases h : b.val ≤ a.val <;> simp [truncMatrix, h]

end ExactFourier.CoefficientTime

end

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FixedConvolution
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of polynomial multiplication to fixed Toeplitz maps

A length-`n` program for the formal product has one output for each of the
`2*n-1` possible coefficients. Pinning its second operand gives all rows of a
fixed convolution at the same binary-gate budget. Reading the low coefficients
gives the triangular Toeplitz map, and reading the middle coefficients of a
padded product gives arbitrary signed offsets.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

/-- The coefficient of degree `d` in the product of two generic polynomials of length `n`. -/
noncomputable def convolutionCoefficient (R : Type*) [CommRing R] (n d : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ i : Fin n, X (.inl i) *
    ∑ j : Fin n, if i.val + j.val = d then X (.inr j) else 0

variable {R K : Type*} [CommRing R]

/-- Correctness in the coefficient ring before specialization to any target field. -/
def ComputesConvolution {n r : ℕ}
    (P : MatrixMultiplication.Arithmetic.Program R (Fin n ⊕ Fin n) r)
    (out : Fin (2*n-1) → Fin r) : Prop :=
  ∀ d, registerPolynomial P (out d) = convolutionCoefficient R n d.val

variable [Field K]

/-- The pinned convolution applied to the first operand. -/
def fixedConvolutionMatrix {n : ℕ} (y : Fin n → K) : Matrix (Fin (2*n-1)) (Fin n) K :=
  fun d i => ∑ j, if i.val + j.val = d.val then y j else 0

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_LayerSynchronization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronized monomial and shear layers

Each step of a word reserves one monomial slot followed by one shear slot.
The unused slot is the identity. Disjoint parallel calls and tensor products
can therefore share a common depth, independently of the number of calls.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped BigOperators Kronecker

/-- The finite tensor product, indexed by tuples of coordinates. -/
def gridTensor {K : Type*} [CommMonoid K] {ι : Type*} [Fintype ι] {I : ι → Type*}
    (A : ∀ i, Matrix (I i) (I i) K) : Matrix (∀ i, I i) (∀ i, I i) K :=
  fun x y => ∏ i, A i (x i) (y i)

/-- The two types of layers in the grid construction. -/
inductive LayerKind where
  | monomial | shear

/-- The elementary shear, with its first register incremented by its second. -/
def unitShear (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]

/-- Monomial layers are permutations and unit scalings. Shear layers are
disjoint blocks of tensor powers of the elementary shear, allowing a
permutation of the register labels. Both descriptions are stable under
tensor products and disjoint parallel composition. -/
inductive LayerMatrix {K : Type*} [CommSemiring K] :
    (kind : LayerKind) → {I : Type} → [Fintype I] → [DecidableEq I] → Matrix I I K → Prop where
  | id (kind) {I : Type} [Fintype I] [DecidableEq I] :
      LayerMatrix kind (1 : Matrix I I K)
  | monomial {I : Type} [Fintype I] [DecidableEq I] (e : Equiv.Perm I) (d : I → Kˣ) :
      LayerMatrix .monomial (fun i j => if e i = j then (d i : K) else 0)
  | unitShear : LayerMatrix .shear (FiniteFourier.unitShear K)
  | relabel {kind I J} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {A : Matrix I I K} (e : I ≃ J) (hA : LayerMatrix kind A) :
      LayerMatrix kind (A.submatrix e.symm e.symm)
  | tensor {kind I J} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {A : Matrix I I K} {B : Matrix J J K} (hA : LayerMatrix kind A) (hB : LayerMatrix kind B) :
      LayerMatrix kind (A ⊗ₖ B)
  | parallel {kind I J} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {A : Matrix I I K} {B : Matrix J J K} (hA : LayerMatrix kind A) (hB : LayerMatrix kind B) :
      LayerMatrix kind (Matrix.fromBlocks A 0 0 B)
  | grid {kind ι} [Fintype ι] [DecidableEq ι] {I : ι → Type}
      [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
      {A : ∀ i, Matrix (I i) (I i) K} (hA : ∀ i, LayerMatrix kind (A i)) :
      LayerMatrix kind (gridTensor A)
  | blocks {kind ι} [Fintype ι] [DecidableEq ι] {I : ι → Type}
      [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
      {A : ∀ i, Matrix (I i) (I i) K} (hA : ∀ i, LayerMatrix kind (A i)) :
      LayerMatrix kind (Matrix.blockDiagonal' A)

variable {K : Type*} [CommSemiring K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- A word with exactly `d` monomial/shear pairs, including any padding. -/
def LayerWord : ℕ → Matrix I I K → Prop
  | 0, A => A = 1
  | d + 1, A => ∃ M S P, LayerMatrix .monomial M ∧ LayerMatrix .shear S ∧
      LayerWord d P ∧ A = S * M * P

/-- Separate one designated fiber from all other registers. -/
def splitFiber (I : Type) {J : Type} [DecidableEq J] (j : J) :
    I × J ≃ I ⊕ (I × {k : J // k ≠ j}) where
  toFun p := if h : p.2 = j then Sum.inl p.1 else Sum.inr (p.1, ⟨p.2, h⟩)
  invFun := Sum.elim (fun i => (i, j)) (fun p => (p.1, p.2.val))
  left_inv := by rintro ⟨x, k⟩; by_cases hk : k = j <;> simp [hk]
  right_inv := by rintro (x | ⟨x, k, hk⟩) <;> simp_all

/-- Regroup the columns of a rectangular array according to an arbitrary
partition of the fiber indices. -/
def regroupFibers {B : Type} (F : B → Type) (I : Type) :
    I × (Σ j, F j) ≃ (Σ j, I × F j) where
  toFun x := ⟨x.2.1, (x.1, x.2.2)⟩
  invFun x := (x.2.1, ⟨x.1, x.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridInputs
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two companion circuit estimates used by the grid theorem

Specialization of the integral polynomial-multiplication construction at one
fixed operand gives the truncated convolution estimate. The second estimate
is the companion construction on tensor powers of the integral unit shear.
The same constants apply across all fields.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The fixed-operand convolution bound used in the grid proof. -/
def FixedConvolutionBound (K : Type*) [Field K] (β C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : PowerSeries K,
    (complexity (ExactFourier.CoefficientTime.truncMatrix n f) : ℝ) ≤
      C * (n : ℝ) * (1 + Real.logb 2 n)^β

/-- The integral `2×2` shear tensor circuit estimate at a fixed exponent. -/
def ShearTensorBound (K : Type*) [CommSemiring K] (β C : ℝ) : Prop :=
  ∀ j : ℕ, (complexity (gridTensor (fun _ : Fin j => unitShear K)) : ℝ) ≤
    C * (2 : ℝ)^j * (1 + (j : ℝ))^β

/-- The two companion inputs, with constants uniform over the ground fields. -/
def UniformGridInputs : Prop :=
  ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K],
    FixedConvolutionBound K β C ∧ ShearTensorBound K β C

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralGridInputs
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two integral companion constructions

The fixed-convolution hypothesis comes from the formal integer polynomial
multiplication circuit. The tensor-power shear hypothesis comes from integer
binary linear gates. In both cases exactly the same cost bound works in every
characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section MapCoefficients

variable {R K I O W : Type*} [Semiring R] [Semiring K]

def BinaryGate.mapCoeff (g : BinaryGate R W) (φ : R →+* K) : BinaryGate K W :=
  ⟨g.left, g.right, φ g.leftCoeff, φ g.rightCoeff⟩

def Readout.mapCoeff (z : Readout R W) (φ : R →+* K) : Readout K W :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled (φ c) w

/-- Change the coefficient semiring of a straight-line program. -/
def Program.mapCoeff (φ : R →+* K) : {s : ℕ} → Program R I s → Program K I s
  | _, .nil => .nil
  | _, .step p g => .step (p.mapCoeff φ) (g.mapCoeff φ)

/-- Specialization preserves the exact number of gates and maps all readout weights. -/
def Circuit.mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K) : Circuit K I O s :=
  ⟨p.program.mapCoeff φ, fun o => (p.output o).mapCoeff φ⟩

end MapCoefficients

/-- Integral operation-count statement needed of the length-`n` formal convolution circuits. -/
def IntegralConvolutionBound (β C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (r : ℕ) (p : MatrixMultiplication.Arithmetic.Program ℤ (Fin n ⊕ Fin n) r)
      (out : Fin (2*n-1) → Fin r), ComputesConvolution p out ∧
      (p.cost : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ β

/-- Integral linear gate count for the simultaneous tensor-power shear. -/
def IntegralShearBound (β C : ℝ) : Prop :=
  ∀ j : ℕ, ∃ (s : ℕ) (p : Circuit ℤ (Fin j → Fin 2) (Fin j → Fin 2) s),
    p.matrix = gridTensor (fun _ : Fin j => (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (s : ℝ) ≤ C * (2 : ℝ)^j * (1 + (j : ℝ))^β

/-- The two characteristic-independent integral circuit estimates in the
companion's Theorems 9.3 and 11.1, specialized to the operations used here. -/
def IntegralCircuitInputs : Prop :=
  ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C > (0 : ℝ),
    IntegralConvolutionBound β C ∧ IntegralShearBound β C

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.SpectralBooks_BorderCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree-component border circuit size

The circuits are division-free straight-line programs with arbitrary fanout. Their scalar and
variable inputs are free, and each binary addition, subtraction or multiplication costs one.
Only coefficients of the specified total degree enter the affine space of the border model.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic MvPolynomial

variable {F σ ρ : Type*}

section PolynomialEvaluation

variable [CommRing F]

/-- Every formal polynomial occurs at an output register of a finite circuit. -/
theorem exists_registerPolynomial (f : MvPolynomial σ F) :
    ∃ (r : ℕ) (p : Program F σ r) (o : Fin r), registerPolynomial p o = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, Program.nil.step (.constant a), 0, rfl⟩
  | add f g hf hg =>
    obtain ⟨r, p, i, rfl⟩ := hf
    obtain ⟨s, q, j, rfl⟩ := hg
    refine ⟨_, (p.append q).step (.add (Program.oldIndex _ _ i) (Program.newIndex _ _ j)), 0, ?_⟩
    exact congrArg₂ (· + ·) (registerPolynomial_append_old p q i) (registerPolynomial_append_new p q j)
  | mul_X f j hf =>
    obtain ⟨r, p, i, rfl⟩ := hf
    exact ⟨_, (p.step (.input j)).step (.mul i.succ 0), 0, rfl⟩

end PolynomialEvaluation

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The minimum integral circuit size for formal polynomial multiplication

A finite circuit can compute all the coefficient polynomials simultaneously.
Consequently the least size is attained, including for the empty input.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks

theorem exists_polynomial_family {R I : Type*} [CommRing R] (m : ℕ)
    (f : Fin m → MvPolynomial I R) :
    ∃ (r : ℕ) (p : MatrixMultiplication.Arithmetic.Program R I r) (out : Fin m → Fin r),
      ∀ i, registerPolynomial p (out i) = f i := by
  induction m with
  | zero => exact ⟨0, .nil, Fin.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨a, p, u, hu⟩ := exists_registerPolynomial (f 0)
    obtain ⟨b, q, v, hv⟩ := ih (fun j => f j.succ)
    let out : Fin (m + 1) → Fin (a + b) := Fin.cases
      (MatrixMultiplication.Arithmetic.Program.oldIndex a b u)
      (fun j => MatrixMultiplication.Arithmetic.Program.newIndex a b (v j))
    refine ⟨a + b, p.append q, out, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (registerPolynomial_append_old p q u).trans hu
    · exact (registerPolynomial_append_new p q (v j)).trans (hv j)

theorem exists_convolution_cost (n : ℕ) :
    ∃ (c r : ℕ) (p : MatrixMultiplication.Arithmetic.Program ℤ (Fin n ⊕ Fin n) r)
      (out : Fin (2*n-1) → Fin r), ComputesConvolution p out ∧ p.cost = c := by
  obtain ⟨r, p, out, hp⟩ := exists_polynomial_family (2*n-1)
    (fun d => convolutionCoefficient ℤ n d.val)
  exact ⟨p.cost, r, p, out, hp, rfl⟩

/-- Least count of binary arithmetic operations in an integral circuit computing
all coefficients of the product of two generic length-`n` polynomials. -/
noncomputable def integralConvolutionCost (n : ℕ) : ℕ := by
  classical exact Nat.find (exists_convolution_cost n)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cost recurrence for integral convolution

In the integral descent the shorter lengths have logarithm at most a fixed
power less than one of the parent logarithm. The input and output maps add
a power of the logarithm of that logarithm. This file closes the recurrence
of Section 9 of *Near-square-root logarithmic overhead for integer
multiplication and exact transforms*.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Real
open scoped Topology

/-- The predecessor manuscript's function `Gβ`, extended constantly below 3. -/
noncomputable def convolutionGauge (β t : ℝ) : ℝ :=
  (max 3 t)^β * (Real.log (max 3 t))^(2-β)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionEnvelope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shorter-length envelope in the integral convolution bound -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter

/-- Scalar operation count per input coefficient of the smallest integral
multiplication circuit. -/
noncomputable def convolutionRate (n : ℕ) : ℝ := (integralConvolutionCost n : ℝ) / n

/-- The envelope `1 + max_{1≤j ≤ s} D(j)/j` from the cost recurrence. -/
noncomputable def convolutionEnvelope (s : ℕ) : ℝ :=
  if h : 0 < s then 1 + (Finset.Icc 1 s).sup' ⟨s, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩ convolutionRate
  else 1

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitParallel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel copies of binary linear circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P T : Type*}

section Semiring

variable [Semiring K]

def liftInputs {s : ℕ} (p : Circuit K I O s) (f : I → J) : Circuit K J O s :=
  p.rewire (fun i => (1, f i)) (fun o => (1, o))

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolution
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear reductions with open convolution gates

An integer open reduction uses the same linear map on each operand. Its
nonlinear gates are ordinary convolutions on disjoint pairs of blocks.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

/-- The coefficient vector of ordinary (untruncated) convolution. -/
def openConv (R : Type*) [CommRing R] (n : ℕ) (x y : Fin n → R) (k : Fin (2*n-1)) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val = k.val then x i * y j else 0

/-- The two linear circuits around a collection of unfilled convolution gates. -/
structure OpenConvolution (R : Type*) (n : ℕ) (B : Type*) (len : B → ℕ) where
  inputSize : ℕ
  outputSize : ℕ
  input : Circuit R (Fin n) (Σ b, Fin (len b)) inputSize
  output : Circuit R (Σ b, Fin (2*len b-1)) (Fin (2*n-1)) outputSize

namespace OpenConvolution

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} {len : B → ℕ}

/-- The vector of ordinary convolution outputs at the unfinished gates. -/
def children (p : OpenConvolution R n B len) (x y : Fin n → R) (bk : Σ b, Fin (2*len b-1)) : R :=
  openConv R (len bk.1) (fun i => p.input.eval x ⟨bk.1, i⟩)
    (fun i => p.input.eval y ⟨bk.1, i⟩) bk.2

/-- Evaluate both input circuits, the open convolution gates, and the output circuit. -/
def eval (p : OpenConvolution R n B len) (x y : Fin n → R) (k : Fin (2*n-1)) : R :=
  p.output.eval (p.children x y) k

/-- Both input maps are counted since they run on different operands. -/
def linearCost (p : OpenConvolution R n B len) : ℕ := 2*p.inputSize + p.outputSize

/-- The reduction gives the stated scalar multiple of every coefficient. -/
def RealizesMultiple (p : OpenConvolution R n B len) (D : R) : Prop :=
  ∀ x y k, p.eval x y k = D * openConv R n x y k

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetQuadratic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common quadratic projections for a packed jet product

For a coefficient written in the basis `1, η`, use the same three input rows
on both sides of each ordinary base-ring convolution. The decoder uses only
the two coefficients of the relation `η² = c + η d`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The common input rows of the three convolution children. -/
def quadraticRow {M : Type*} [Add M] (x y : M) (j : Fin 3) : M :=
  if j = 0 then x else if j = 1 then y else x + y

/-- The two base-ring output coordinates for a quadratic generator with
relation `η² = c + η d`. -/
def quadraticDecode {A : Type*} [Ring A] (c d : A) (p : Fin 3 → A) : A × A :=
  (p 0 + c * p 1, p 2 - p 0 - p 1 + d * p 1)

/-- Interpret a pair of base-ring polynomials coefficientwise in the power basis. -/
noncomputable def quadraticPolynomial (φ : R →+* S) (η : S) (u v : R[X]) : S[X] :=
  u.map φ + C η * v.map φ

/-- One addition supplies all three projections of one quadratic coefficient. -/
def quadraticInputGate (R : Type*) [CommRing R] : Circuit R (Fin 2) (Fin 3) 1 where
  program := Program.nil.step ⟨.inl 0, .inl 1, 1, 1⟩
  output j := if j = 0 then .scaled 1 (.inl 0) else if j = 1 then .scaled 1 (.inl 1)
    else .scaled 1 (.inr 0)

/-- Three binary linear gates compute both output coordinates. -/
def quadraticOutputGates (c d : R) : Circuit R (Fin 3) (Fin 2) 3 where
  program := ((Program.nil.step ⟨.inl 0, .inl 1, 1, c⟩).step
    ⟨.inl 2, .inl 0, 1, -1⟩).step ⟨.inr 0, .inl 1, 1, d-1⟩
  output j := if j = 0 then .scaled 1 (.inr (0 : Fin 1).succ.succ) else .scaled 1 (.inr 0)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetReduction_ConvolutionJetReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Monic reduction by two fixed-operand convolutions

For a monic degree-`e` polynomial, a dividend of degree below `2e` can be
reduced using two length-`e` truncated products. Both fixed operands are
polynomials over the original coefficient ring, including over the integers.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace JetReduction

open Polynomial
open scoped PowerSeries

noncomputable section
variable {R : Type*} [CommRing R]

/-- The first `e` coefficients. -/
def low (e : ℕ) (p : R[X]) : R[X] := PowerSeries.trunc e (p : R⟦X⟧)

/-- The reversed high half of a dividend of length `2e`. -/
def highRev (e : ℕ) (p : R[X]) : R[X] := low e (p.reflect (e + (e - 1)))

/-- Precomputed reciprocal of the reversed modulus to precision `e`.
The reversed polynomial has constant coefficient one when the modulus is monic
of degree `e`. -/
def reciprocal (e : ℕ) (m : R[X]) : R[X] :=
  PowerSeries.trunc e (PowerSeries.invOfUnit (m.reflect e : R⟦X⟧) 1)

/-- The Euclidean quotient reconstructed from one length-`e` convolution. -/
def quotient (e : ℕ) (m y : R[X]) : R[X] :=
  (low e (reciprocal e m * highRev e y)).reflect (e - 1)

/-- The low half of the dividend, corrected by one further length-`e`
convolution with the low half of the modulus. -/
def reduce (e : ℕ) (m y : R[X]) : R[X] :=
  low e y - low e (low e m * quotient e m y)

end
end JetReduction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJet
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed multiplication of truncated cyclotomic jets

A jet over a monogenic coefficient algebra has a rectangular array of
coefficients. Padded Kronecker substitution recovers each raw product row
from an ordinary polynomial product. This works over arbitrary commutative
coefficient rings, in particular the quadratic orders in integral descent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators Classical

noncomputable section
variable {S : Type*} [CommRing S] {e h : ℕ}

/-- Rectangular coefficients in the powers of the jet variable and of the
coefficient algebra generator, respectively. -/
abbrev JetArray (S : Type*) (e h : ℕ) := Fin h × Fin e → S

/-- Bivariate polynomial lift before either monic relation has been imposed. -/
def jetBivariate (a : JetArray S e h) : Polynomial S[X] :=
  ∑ i : Fin h × Fin e, monomial i.1.val (monomial i.2.val (a i))

/-- Substitute the same univariate indeterminate for the coefficient variable,
and its `(2e-1)`-st power for the jet variable. -/
def jetPack (a : JetArray S e h) : S[X] :=
  ∑ i : Fin h × Fin e, monomial (i.1.val * (2*e-1) + i.2.val) (a i)

/-- Read a product row in the coefficient variable. -/
def unpackJetRow (e : ℕ) (p : S[X]) (t : ℕ) : S[X] :=
  ofFn (2*e-1) (fun k => p.coeff (t*(2*e-1)+k.val))

/-- The iterated quotient `(S[Y]/(m))[z]/(z^h)`. -/
abbrev JetQuotient (m : S[X]) (h : ℕ) := AdjoinRoot ((X : (AdjoinRoot m)[X]) ^ h)

/-- Interpret the input array in the iterated quotient. -/
def jetQuotientValue (m : S[X]) (a : JetArray S e h) : JetQuotient m h :=
  AdjoinRoot.mk (X ^ h) ((jetBivariate a).map (AdjoinRoot.mk m))

/-- Keep the first `h` rows and reduce each by the coefficient modulus. -/
def jetProductRows (e h : ℕ) (m p : S[X]) : Polynomial S[X] :=
  ofFn h fun t => (unpackJetRow e p t.val) %ₘ m

variable {R : Type*} [CommRing R]

/-- Decode the two base-ring entries of each cell in the quadratic power basis. -/
def quadraticJetArray (φ : R →+* S) (η : S) (u v : JetArray R e h) : JetArray S e h :=
  fun i => φ (u i) + η * φ (v i)

/-- Common input to child `j` at length `2eh`, as a vector over the base ring. -/
def jetChildInput (a₀ a₁ : JetArray R e h) (j : Fin 3) : Fin (2*e*h) → R :=
  fun i => quadraticRow ((jetPack a₀).coeff i) ((jetPack a₁).coeff i) j

/-- Decode the three untruncated base-ring convolutions as a single packed
polynomial over the quadratic order. -/
def jetChildProduct (φ : R →+* S) (η : S) (c d : R) (a₀ a₁ b₀ b₁ : JetArray R e h) : S[X] :=
  ofFn (2*(2*e*h)-1) fun k =>
    let q := quadraticDecode c d (fun j =>
      openConv R (2*e*h) (jetChildInput a₀ a₁ j) (jetChildInput b₀ b₁ j) k)
    φ q.1 + η * φ q.2

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetPackingCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit for sparse packing and quadratic projections of a jet

Each packed coefficient reads at most one array cell. Fill all other positions
with zero, then form the three common projection rows for the variable-operand
convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

noncomputable section
variable {R : Type*} [CommRing R] {e h : ℕ}

def jetIndex (i : Fin h × Fin e) : ℕ := i.1.val * (2*e-1) + i.2.val

/-- Both coordinates of every packed coefficient are available as free readouts. -/
def jetPackingCircuit (R : Type*) [CommRing R] (e h : ℕ) :
    Circuit R ((Fin h × Fin e) × Fin 2) (Σ _ : Fin (2*e*h), Fin 2) 0 where
  program := .nil
  output k := if hk : ∃ i : Fin h × Fin e, jetIndex i = k.1.val then
    .scaled 1 (.inl (hk.choose, k.2)) else .zero

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetReduction_ConvolutionJetReductionCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit size for fixed monic reduction in the jet product

The two truncated convolutions specialize integral convolution circuits at
fixed operands. Taking a half and reversing its order use only free readouts.
Each output coefficient then needs one subtraction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace JetReduction

open Polynomial
open scoped Classical PowerSeries

noncomputable section
variable {R : Type*} [CommRing R] {e : ℕ}

def readWires {I O : Type*} (idx : O → I) : Circuit R I O 0 :=
  ⟨.nil, fun i => .scaled 1 (.inl (idx i))⟩

end
end JetReduction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetReadout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the reduced rows of a packed jet product

Each row has `2e-1` packed coefficients. Append a zero coefficient before
running the two length-`2e` monic-reduction inputs for its quadratic
coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical
noncomputable section

theorem jetRowIndex_lt {e h k : ℕ} (t : Fin h) (hk : k < 2*e-1) :
    t.val * (2*e-1) + k < 2*(2*e*h)-1 := by
  have ht := Nat.mul_le_mul_right (2*e-1) t.isLt
  change (t.val+1)*(2*e-1) ≤ h*(2*e-1) at ht
  rw [Nat.add_mul, one_mul] at ht
  have hd : h*(2*e-1) ≤ 2*e*h :=
    (Nat.mul_le_mul_left h (Nat.sub_le (2*e) 1)).trans_eq (Nat.mul_comm _ _)
  omega

/-- Read the packed coefficient in a jet row. The last slot is zero padding. -/
def jetRowSource (e h : ℕ) (t : Fin h) (i : Fin (2*e)) :
    Option (Fin (2*(2*e*h)-1)) :=
  if hi : i.val < 2*e-1 then some ⟨t.val * (2*e-1) + i.val, jetRowIndex_lt t hi⟩ else none

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- The padded input vector for reducing a single scalar coordinate of a row. -/
def jetScalarRow (p : Fin (2*(2*e*h)-1) → R) (t : Fin h) (i : Fin (2*e)) : R :=
  match jetRowSource e h t i with
  | some j => p j
  | none => 0

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three open convolutions for multiplication in a cyclotomic jet ring

The common input circuit packs the two quadratic coordinates. The output
circuit decodes their base-ring product, reads the first jet rows, and reduces
each coordinate row by a fixed monic modulus. All linear gate coefficients
belong to the base ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- Each base-coordinate wire of the Karatsuba decoder. -/
def jetDecodeCoordinate (c d : R) {n : ℕ} (p : (Σ _ : Fin n, Fin 3) → R)
    (q : Fin 2) (k : Fin n) : R :=
  let y := quadraticDecode c d (fun j => p ⟨k, j⟩)
  if q = 0 then y.1 else y.2

/-- The readout expected of the output circuit, indexed by quadratic
coordinate, jet degree and cyclotomic degree. -/
def jetOutputCoordinate (m : R[X]) (c d : R) (p : (Σ _ : Fin (2*(2*e*h)-1), Fin 3) → R)
    (i : (Fin 2 × Fin h) × Fin e) : R :=
  (ofFn (2*e) (jetScalarRow (jetDecodeCoordinate c d p i.1.1) i.1.2) %ₘ m).coeff i.2.val

def paddedRowCircuit (R : Type*) [CommRing R] (e h : ℕ) :
    Circuit R (Σ _ : Fin (2*(2*e*h)-1), Fin 2) ((Fin 2 × Fin h) × Fin (2*e)) 0 where
  program := .nil
  output i := match jetRowSource e h i.1.2 i.2 with
    | some k => .scaled 1 (.inl ⟨k,i.1.1⟩)
    | none => .zero

/-- Interpret a vector of output coordinates in the actual iterated quotient. -/
def jetOutputValue (φ : R →+* S) (η : S) (m : R[X]) (y : (Fin 2 × Fin h) × Fin e → R) :
    JetQuotient (m.map φ) h :=
  AdjoinRoot.mk (X ^ h) ((ofFn h fun t =>
    quadraticPolynomial φ η (ofFn e (fun i => y ((0,t),i))) (ofFn e (fun i => y ((1,t),i)))).map
    (AdjoinRoot.mk (m.map φ)))

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetCircuitDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a linear circuit to two scalar coordinates

A multiplication by a fixed quadratic scalar uses two binary gates. Thus an
original binary gate uses at most six base-ring gates. A scaled output may
need two more gates even though scaling on an output is free in the original
circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace QuadraticDescent

variable {R S I J O : Type*} [CommRing R] [CommRing S]
variable (φ : R →+* S) (η : S)

/-- Interpret pairs of base coordinates as quadratic scalars. -/
def decode (x : I × Fin 2 → R) (i : I) : S := φ (x (i,0)) + η * φ (x (i,1))

/-- A pair of available base wires which decodes to the specified scalar signal. -/
def Represented {n : ℕ} (p : Program R J n) (f : (J → R) → S) : Prop :=
  ∃ u v, Available p u ∧ Available p v ∧ ∀ x, φ (u x) + η * φ (v x) = f x

abbrev Keeps {m n : ℕ} (p : Program R J m) (q : Program R J n) :=
  ∀ u, Available p u → Available q u

end QuadraticDescent

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetCyclotomic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclotomic jet multiplication over the Gaussian and Eisenstein orders

The fixed modulus for each row is the image of the integral cyclotomic
polynomial `Φ_M`. Its degree is `φ(M)` over every nontrivial base ring.
The first quadratic extension is obtained by adjoining a zero of `Φ₄`
or `Φ₃`, with power basis `1, η`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section

open Polynomial

variable (R : Type*) [CommRing R]

/-- Three length-`2 φ(M) h` base-ring convolutions multiplied by fixed linear
encoder and decoder circuits compute a product in
`(R[η][Y]/(Φ_M))[z]/(z^h)`, for `η` a root of `Φ_k`. -/
def CyclotomicJetCircuits (k M h : ℕ) : Prop :=
  let e := M.totient
  let m := cyclotomic M R
  let φ := algebraMap R (AdjoinRoot (cyclotomic k R))
  let η := AdjoinRoot.root (cyclotomic k R)
  ∃ (u v : ℕ) (enc : Circuit R ((Fin h × Fin e) × Fin 2) (Σ _ : Fin (2*e*h), Fin 3) u)
    (dec : Circuit R (Σ _ : Fin (2*(2*e*h)-1), Fin 3) ((Fin 2 × Fin h) × Fin e) v),
    u ≤ 2*e*h ∧ v ≤ 3*(2*(2*e*h)-1) + 2*h*(2*integralConvolutionCost e+e) ∧
    ∀ x y, let z := fun k : Σ _ : Fin (2*(2*e*h)-1), Fin 3 =>
      openConv R (2*e*h) (fun i => enc.eval x ⟨i,k.2⟩) (fun i => enc.eval y ⟨i,k.2⟩) k.1
    jetOutputValue φ η m (dec.eval z) =
      jetQuotientValue (m.map φ) (quadraticJetArray φ η (fun i => x (i,0)) (fun i => x (i,1))) *
      jetQuotientValue (m.map φ) (quadraticJetArray φ η (fun i => y (i,0)) (fun i => y (i,1)))

end

section

open Polynomial
open scoped Classical

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- Interpret the decoded coefficient array with a modulus over the quadratic order. -/
def jetOutputValueOver (φ : R →+* S) (η : S) (m : S[X]) (y : (Fin 2 × Fin h) × Fin e → R) :
    JetQuotient m h :=
  AdjoinRoot.mk (X ^ h) ((ofFn h fun t => ofFn e fun i =>
    φ (y ((0,t),i)) + η * φ (y ((1,t),i))).map (AdjoinRoot.mk m))

/-- Product circuits with an arbitrary coefficient modulus over the quadratic order.
The fixed monic-reduction circuit in each row is restricted to the two base
coordinates before independent copies are run. -/
def JetCircuitsOver (φ : R →+* S) (η : S) (m : S[X]) (e h : ℕ) : Prop :=
  ∃ (u v : ℕ) (enc : Circuit R ((Fin h × Fin e) × Fin 2) (Σ _ : Fin (2*e*h), Fin 3) u)
    (dec : Circuit R (Σ _ : Fin (2*(2*e*h)-1), Fin 3) ((Fin 2 × Fin h) × Fin e) v),
    u ≤ 2*e*h ∧ v ≤ 3*(2*(2*e*h)-1) + h*(6*(2*integralConvolutionCost e+e) + 2*e) ∧
    ∀ x y, let z := fun k : Σ _ : Fin (2*(2*e*h)-1), Fin 3 =>
      openConv R (2*e*h) (fun i => enc.eval x ⟨i,k.2⟩) (fun i => enc.eval y ⟨i,k.2⟩) k.1
    jetOutputValueOver φ η m (dec.eval z) =
      jetQuotientValue m (quadraticJetArray φ η (fun i => x (i,0)) (fun i => x (i,1))) *
      jetQuotientValue m (quadraticJetArray φ η (fun i => y (i,0)) (fun i => y (i,1)))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Power-basis coordinates of a quadratic jet block

The decoder orders the quadratic, jet, and coefficient indices differently from the
encoder. Both orders represent the same power basis in the iterated monic quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- The rectangular monomial expansion consists of the power-basis expansions of its rows. -/
theorem jetBivariate_eq_ofFn (a : JetArray S e h) :
    jetBivariate a = ofFn h (fun t => ofFn e (fun i => a (t,i))) := by
  simp only [jetBivariate, ofFn_eq_sum_monomial, Fintype.sum_prod_type, map_sum]

/-- Evaluating the first `deg m` powers of the root gives exactly the monic power basis. -/
theorem mk_ofFn_bijective {m : S[X]} (hm : m.Monic) (hd : m.natDegree = e) :
    Function.Bijective (fun c : Fin e → S => AdjoinRoot.mk m (ofFn e c)) := by
  subst e
  have H := (AdjoinRoot.powerBasisAux' hm).equivFun.symm.bijective
  unfold AdjoinRoot.powerBasisAux' at H
  rw [Module.Basis.equivFun_ofEquivFun] at H
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext c
  rw [ofFn_eq_sum_monomial]
  rfl

theorem jetQuotientValue_eq_nested (m : S[X]) (a : JetArray S e h) :
    jetQuotientValue m a = AdjoinRoot.mk (X ^ h)
      (ofFn h (fun t => AdjoinRoot.mk m (ofFn e fun i => a (t,i)))) := by
  simp only [jetQuotientValue, jetBivariate_eq_ofFn, ofFn_eq_sum_monomial, Polynomial.map_sum,
    map_monomial]

/-- A jet over a positive-degree monic modulus has a unique rectangular coefficient array. -/
theorem adjoinRoot_nontrivial_of_monic_Q556_p0 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

theorem jetQuotientValue_bijective {m : S[X]} (hm : m.Monic) (hd : m.natDegree = e)
    (he : 0 < e) : Function.Bijective (jetQuotientValue (e := e) (h := h) m) := by
  have : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · have : m = 0 := Subsingleton.elim _ _
      simp [this] at hd
      omega
    · exact hs
  have : Nontrivial (AdjoinRoot m) := adjoinRoot_nontrivial_of_monic_Q556_p0 hm (by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast he)
  have outer := mk_ofFn_bijective (monic_X_pow h : ((X : (AdjoinRoot m)[X]) ^ h).Monic)
    (natDegree_X_pow h)
  have inner := mk_ofFn_bijective hm hd
  change Function.Bijective (fun a : JetArray S e h => jetQuotientValue m a)
  simp only [jetQuotientValue_eq_nested]
  constructor
  · intro a b hab
    have H := outer.injective hab
    funext ⟨t,i⟩
    exact congrFun (inner.injective (congrFun H t)) i
  · intro z
    obtain ⟨c,hc⟩ := outer.surjective z
    choose d hd using fun t => inner.surjective (c t)
    exact ⟨fun i => d i.1 i.2, by simpa only [hd] using hc⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed jet multipliers in operand coordinate order

Both ends of each circuit use the jet degree, coefficient degree, and quadratic
coordinate order of the mixed-radix operand. The permutation costs no gates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- Interpret the coordinates of an operand in a single jet block. -/
def jetOperandValue (φ : R →+* S) (η : S) (m : S[X])
    (x : (Fin h × Fin e) × Fin 2 → R) : JetQuotient m h :=
  jetQuotientValue m (quadraticJetArray φ η (fun i => x (i,0)) (fun i => x (i,1)))

def operandOrder {g : ℕ}
    (p : Circuit R ((Fin 2 × Fin h) × Fin e) ((Fin 2 × Fin h) × Fin e) g) :
    Circuit R ((Fin h × Fin e) × Fin 2) ((Fin h × Fin e) × Fin 2) g :=
  p.rewire (fun i => (1,(i.1.2,i.2),i.1.1)) (fun i => (1,(i.2,i.1.1),i.1.2))

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix actions on arrays of jets in operand coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- Decode a full array of jets in the coordinate order used for each operand. -/
noncomputable def jetOperandArray {I : Type*} (φ : R →+* S) (η : S) (m : S[X])
    (x : I × ((Fin h × Fin e) × Fin 2) → R) (i : I) : JetQuotient m h :=
  jetOperandValue φ η m (fun j => x (i,j))

/-- A base-ring circuit acting by a prescribed jet matrix after coordinate decoding. -/
def JetMatrixCircuit (φ : R →+* S) (η : S) (m : S[X]) (e h : ℕ)
    {I O : Type*} [Fintype I] (A : Matrix O I (JetQuotient m h)) (C : ℝ) : Prop :=
  ∃ g : ℕ, (g : ℝ) ≤ C ∧
    ∃ q : Circuit R (I × ((Fin h × Fin e) × Fin 2)) (O × ((Fin h × Fin e) × Fin 2)) g,
      ∀ x, jetOperandArray φ η m (q.eval x) = A *ᵥ jetOperandArray φ η m x

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication between the two jet specializations

The descent computes a product at the long jet at zero and reads it at the short jet at one.
The structure constants are products over the active axes. A binomial wrap contributes a
linear polynomial, and a simultaneous quadratic reduction contributes a second linear factor.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The jet algebra in the parameter at an endpoint. -/
abbrev Jet (R : Type*) [CommRing R] (h : ℕ) := AdjoinRoot ((X : R[X]) ^ h)

/-- Specialization at (t=a+z) in the length-(h) jet. -/
noncomputable def specialize (a : R) (h : ℕ) : R[X] →ₐ[R] Jet R h :=
  (aeval (AdjoinRoot.root ((X : R[X]) ^ h))).comp (taylorAlgHom a)

/-- Read a jet as a polynomial in the common parameter centered at (a). -/
noncomputable def liftJet (a : R) (h : ℕ) : Jet R h →ₗ[R] R[X] :=
  (taylor (-a)).comp (AdjoinRoot.modByMonicHom (monic_X_pow h))

/-- The linear recovery map between the two endpoints. -/
noncomputable def readAtOne (H r : ℕ) : Jet R H →ₗ[R] Jet R r :=
  (specialize (1 : R) r).toLinearMap.comp (liftJet 0 H)

/-- Ordinary structure-constant multiplication in a finite basis. -/
def multiply {ι A : Type*} [Fintype ι] [CommSemiring A] (c : ι → ι → ι → A)
    (x y : ι → A) (k : ι) : A :=
  ∑ i, ∑ j, x i * y j * c i j k

variable {ι : Type*} [Fintype ι]


/-- The binomial on an active axis is `Y^m = f(t)`. -/
noncomputable def binomial (β : R) : R[X] := 1 + C (β - 1) * X

/-- Coefficients on `1,U` after the reduction `U² = -U - ρt`. -/
noncomputable def quadraticCoeff (ρ : R) (a b k : Fin 2) : R[X] :=
  if a.val + b.val < 2 then (if k.val = a.val + b.val then 1 else 0)
  else if k = 0 then -(C ρ * X) else -1

/-- Coefficient on `Y^k` after the binomial reduction. Two basis inputs wrap at most once. -/
noncomputable def binomialCoeff (β : R) {m : ℕ} (a b k : Fin m) : R[X] :=
  if k.val = (a.val + b.val) % m then (if a.val + b.val < m then 1 else binomial β)
  else 0

variable {A : Type*} [CommRing A]

/-- The coefficient in a product of basis monomials on the active axes. The quadratic and
binomial reductions are independent on each axis. -/
noncomputable def integralCoeff {σ : Type*} [Fintype σ] (ρ β : σ → R) (m : σ → ℕ)
    (a b k : ∀ i, Fin 2 × Fin (m i)) : R[X] :=
  ∏ i, quadraticCoeff (ρ i) (a i).1 (b i).1 (k i).1 *
    binomialCoeff (β i) (a i).2 (b i).2 (k i).2

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridProduct
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensoring the prime-axis changes of basis

The columns for a prime cyclic axis are the images of its monomials in a
product algebra. Their local multiplication tables determine the table for a
product of axes, with independent choices of summands on the axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Matrix
open scoped BigOperators Classical

variable {R σ : Type*} [CommSemiring R] [Fintype σ]
  {G K : σ → Type*} [∀ i, Fintype (G i)] [∀ i, Fintype (K i)]

/-- A possibly rectangular tensor of coordinate matrices. Selecting the rows in
one algebra summand gives such a matrix even when the full basis change is square. -/
def columns (A : ∀ i, Matrix (K i) (G i) R) : Matrix (∀ i, K i) (∀ i, G i) R :=
  fun k g => ∏ i, A i (k i) (g i)

/-- The structure constants in a product monomial basis. -/
def coeff (c : ∀ i, K i → K i → K i → R) (a b k : ∀ i, K i) : R :=
  ∏ i, c i (a i) (b i) (k i)

variable [∀ i, Add (G i)]

/-- Cyclic convolution in the coefficient coordinates of a finite additive group. -/
def cyclicProduct {I : Type*} [Fintype I] [Add I] [DecidableEq I] (x y : I → R) (k : I) : R :=
  ∑ i, ∑ j, if i+j = k then x i*y j else 0

section Sectors

variable (S : Finset σ)

/-- Insert a scalar summand label on every inactive axis. -/
noncomputable def sectorIndex (k : ∀ i : S, K i.val) (i : σ) : Option (K i) :=
  if hi : i ∈ S then some (k ⟨i,hi⟩) else none

/-- The subset-indexed blocks exhaust all rows, including the all-scalar block. -/
noncomputable def sectorEquiv : (Σ S : Finset σ, ∀ i : S, K i.val) ≃ (∀ i, Option (K i)) :=
  Equiv.ofBijective (fun v => sectorIndex v.1 v.2) (by
    constructor
    · rintro ⟨s,k⟩ ⟨t,l⟩ he
      have hs : s = t := by
        ext i
        have h := congrArg Option.isSome (congrFun he i)
        change (sectorIndex s k i).isSome = (sectorIndex t l i).isSome at h
        by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp_all [sectorIndex]
      subst t
      congr 1
      funext i
      have hi := congrFun he i
      exact Option.some.inj (by simpa [sectorIndex,i.property] using hi)
    · intro v
      let s := Finset.univ.filter (fun i => (v i).isSome)
      let k (i : s) : K i.val := (v i.val).get ((Finset.mem_filter.mp i.property).2)
      refine ⟨⟨s,k⟩, funext fun i => ?_⟩
      change sectorIndex s k i = v i
      cases h : v i <;> simp [sectorIndex,s,k,h])

end Sectors
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OccupiedAxes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Traversing the axes of an occupied group

A single axis acts on each fiber with the other coordinates fixed. Traversing
the axes multiplies those commuting matrices to give their tensor product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

/-- Apply the chosen matrix along a single axis, leaving other coordinates fixed. -/
def axisMatrix (A : ∀ i, Matrix (P i) (P i) K) (i : ι) : Matrix (∀ k, P k) (∀ k, P k) K :=
  gridTensor (fun j => if j = i then A j else 1)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OccupiedWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Words that restore occupied workspace

The lower-right identity block requires the workspace to be returned with its
original value on every input. Products can reuse the same workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
variable {K : Type*} [CommSemiring K] {I J W : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

/-- A word on the data registers and an auxiliary array with arbitrary contents. -/
abbrev OccupiedWord (W : Type) [Fintype W] [DecidableEq W] (d : ℕ) (A : Matrix I I K) : Prop :=
  LayerWord d (fromBlocks A 0 0 (1 : Matrix W W K))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FiberSynchronization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The occupied-fibers synchronization lemma

A constant-factor workspace overhead for each individual axis suffices for
the entire tensor product, with a depth multiplier depending only on that
overhead. Discarding spare registers is unnecessary because the algorithm
restores their arbitrarily prescribed values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

/-- The depth multiplier for capacity ratio `c`. Each group has at most
`2*k-1` axes for `k=1+⌈log₂ c⌉`, and takes at most `2*c-1` rounds per axis. -/
def fiberDepthFactor (c : ℕ) : ℕ := (2 * (Nat.clog 2 c + 1) - 1) * (2 * c - 1)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ScalarDescent
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of scalars and independent inputs

Expanding every coordinate of an extension-field matrix in a basis over the
ground field gives its base-field action on a block of inputs. If the final
matrix is defined over the ground field, these blocks separate into independent
copies of exactly the same transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D I J H : Type*} [Fintype D]

/-- Pack a block of ground-field input arrays using a basis of the extension. -/
def packInputs (b : Module.Basis D K E) (x : I × D → K) (i : I) : E :=
  ∑ d, x (i, d) • b d

/-- Unpack the extension array by taking every basis coefficient. -/
def unpackOutputs (b : Module.Basis D K E) (y : J → E) (j : J × D) : K :=
  b.repr (y j.1) j.2

@[simp] theorem unpack_pack (b : Module.Basis D K E) (x : I × D → K) :
    unpackOutputs b (packInputs b x) = x := by
  classical
  ext ⟨i, d⟩
  simp [unpackOutputs, packInputs, Finsupp.single_apply]

@[simp] theorem pack_unpack (b : Module.Basis D K E) (y : I → E) :
    packInputs b (unpackOutputs b y) = y := by
  ext i
  exact b.sum_repr (y i)

/-- Matrix of an extension-field operator in the array of ground-field
coordinates. Each block is multiplication by the corresponding extension scalar. -/
def restrictMatrix (b : Module.Basis D K E) (M : Matrix J I E) : Matrix (J × D) (I × D) K :=
  fun j i ↦ b.repr (M j.1 i.1 * b i.2) j.2

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearLayer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A shear layer is a disjoint sum of cube transforms

Each block carries an independent set of Boolean coordinates. Parallel composition
takes the disjoint union of block labels. Tensoring chooses one block from each
factor and concatenates the Boolean coordinates of those blocks. These operations
give a single simultaneous row and column permutation for the entire layer.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped Kronecker

variable {K : Type*} [CommSemiring K] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure CubeDecomposition {I : Type} (A : Matrix I I K) where
  B : Type
  [fb : Fintype B]
  Z : B → Type
  [fz : ∀ b, Fintype (Z b)]
  tag : I → B
  point : ∀ b, (Z b → Fin 2) → I
  tag_point (b x) : tag (point b x) = b
  covers (i : I) : ∃ x, point (tag i) x = i
  injective (b) : Function.Injective (point b)
  inside (b x y) : A (point b x) (point b y) = ∏ k, unitShear K (x k) (y k)
  outside {b c} (h : b ≠ c) (x y) : A (point b x) (point c y) = 0

attribute [instance] CubeDecomposition.fb CubeDecomposition.fz

namespace CubeDecomposition

def one : CubeDecomposition (1 : Matrix I I K) where
  B := I
  Z := fun _ => Empty
  tag := id
  point b _ := b
  tag_point _ _ := rfl
  covers i := ⟨Empty.elim, rfl⟩
  injective _ _ _ _ := Subsingleton.elim _ _
  inside _ _ _ := by simp
  outside h _ _ := Matrix.one_apply_ne h

def elementary : CubeDecomposition (unitShear K) where
  B := Unit
  Z := fun _ => Unit
  tag _ := ()
  point _ x := x ()
  tag_point _ _ := rfl
  covers i := ⟨fun _ => i, rfl⟩
  injective _ _ _ h := funext fun () => h
  inside _ _ _ := by simp
  outside h := (h (Subsingleton.elim _ _)).elim

def relabel {A : Matrix I I K} (D : CubeDecomposition A) (e : I ≃ J) :
    CubeDecomposition (A.submatrix e.symm e.symm) where
  B := D.B
  Z := D.Z
  tag i := D.tag (e.symm i)
  point b x := e (D.point b x)
  tag_point b x := by simp [D.tag_point]
  covers i := by
    obtain ⟨x, hx⟩ := D.covers (e.symm i)
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply _)⟩
  injective b := e.injective.comp (D.injective b)
  inside b x y := by simpa [submatrix] using D.inside b x y
  outside h x y := by simpa [submatrix] using D.outside h x y

def tensor {A : Matrix I I K} {B : Matrix J J K}
    (D : CubeDecomposition A) (E : CubeDecomposition B) : CubeDecomposition (A ⊗ₖ B) where
  B := D.B × E.B
  Z b := D.Z b.1 ⊕ E.Z b.2
  tag i := (D.tag i.1, E.tag i.2)
  point b x := (D.point b.1 (fun z => x (.inl z)), E.point b.2 (fun z => x (.inr z)))
  tag_point b x := Prod.ext (D.tag_point ..) (E.tag_point ..)
  covers i := by
    obtain ⟨x, hx⟩ := D.covers i.1
    obtain ⟨y, hy⟩ := E.covers i.2
    exact ⟨Sum.elim x y, Prod.ext hx hy⟩
  injective b x y h := by
    have h₁ := D.injective _ (Prod.mk.inj h).1
    have h₂ := E.injective _ (Prod.mk.inj h).2
    funext z
    cases z with
    | inl z => exact congrFun h₁ z
    | inr z => exact congrFun h₂ z
  inside b x y := by rw [kronecker_apply, D.inside, E.inside, Fintype.prod_sum_type]
  outside {b c} h x y := by
    rw [kronecker_apply]
    by_cases h₁ : b.1 = c.1
    · rw [E.outside (fun h₂ => h (Prod.ext h₁ h₂)), mul_zero]
    · rw [D.outside h₁, zero_mul]

def parallel {A : Matrix I I K} {B : Matrix J J K}
    (D : CubeDecomposition A) (E : CubeDecomposition B) : CubeDecomposition (fromBlocks A 0 0 B) where
  B := D.B ⊕ E.B
  Z := Sum.elim D.Z E.Z
  fz := fun b => match b with | .inl b => D.fz b | .inr c => E.fz c
  tag := Sum.map D.tag E.tag
  point := fun b => match b with
    | .inl b => fun x => Sum.inl (D.point b x)
    | .inr b => fun x => Sum.inr (E.point b x)
  tag_point b x := by
    cases b with
    | inl b => exact congrArg Sum.inl (D.tag_point b x)
    | inr b => exact congrArg Sum.inr (E.tag_point b x)
  covers i := by
    cases i with
    | inl i =>
      obtain ⟨x, hx⟩ := D.covers i
      exact ⟨x, congrArg Sum.inl hx⟩
    | inr i =>
      obtain ⟨x, hx⟩ := E.covers i
      exact ⟨x, congrArg Sum.inr hx⟩
  injective b := by
    cases b with
    | inl b => exact Sum.inl_injective.comp (D.injective b)
    | inr b => exact Sum.inr_injective.comp (E.injective b)
  inside b x y := by cases b with
    | inl b => exact D.inside b x y
    | inr b => exact E.inside b x y
  outside {b c} h x y := by
    cases b <;> cases c
    · exact D.outside (fun e => h (congrArg Sum.inl e)) _ _
    · rfl
    · rfl
    · exact E.outside (fun e => h (congrArg Sum.inr e)) _ _

variable {ι : Type} [Fintype ι] {T : ι → Type} {A : ∀ i, Matrix (T i) (T i) K}

def grid [DecidableEq ι] (D : ∀ i, CubeDecomposition (A i)) : CubeDecomposition (gridTensor A) where
  B := ∀ i, (D i).B
  Z b := Σ i, (D i).Z (b i)
  tag x i := (D i).tag (x i)
  point b x i := (D i).point (b i) (fun z => x ⟨i, z⟩)
  tag_point b x := funext fun i => (D i).tag_point ..
  covers x := by
    choose y hy using fun i => (D i).covers (x i)
    exact ⟨Sigma.uncurry y, funext hy⟩
  injective b x y h := by
    apply funext
    rintro ⟨i, z⟩
    exact congrFun ((D i).injective _ (congrFun h i)) z
  inside b x y := by simp_rw [gridTensor, (D _).inside, Fintype.prod_sigma]
  outside {b c} h x y := by
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := by exact not_forall.mp (fun he => h (funext he))
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((D i).outside hi _ _)

def blocks [DecidableEq ι] (D : ∀ i, CubeDecomposition (A i)) :
    CubeDecomposition (blockDiagonal' A) where
  B := Σ i, (D i).B
  Z b := (D b.1).Z b.2
  tag x := ⟨x.1, (D x.1).tag x.2⟩
  point b x := ⟨b.1, (D b.1).point b.2 x⟩
  tag_point b x := congrArg (Sigma.mk b.1) ((D b.1).tag_point ..)
  covers x := by
    obtain ⟨y, hy⟩ := (D x.1).covers x.2
    exact ⟨y, congrArg (Sigma.mk x.1) hy⟩
  injective b x y h := (D b.1).injective _ (sigma_mk_injective h)
  inside b x y := (blockDiagonal'_apply_eq ..).trans ((D b.1).inside ..)
  outside {b c} h x y := by
    obtain ⟨i,b⟩ := b
    obtain ⟨j,c⟩ := c
    by_cases hij : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact (D i).outside (fun he => h (congrArg (Sigma.mk i) he)) _ _
    · exact blockDiagonal'_apply_ne A _ _ hij

end CubeDecomposition

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Upper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of descent for a geometric grid

An extension-field word is simulated on all coordinates of a basis. A
monomial slot requires multiplication by fixed extension scalars. A shear
slot acts independently on the base coordinates. When a word implements a
ground-field matrix, the resulting ground-field circuit realizes one copy
per basis coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D : Type*} [Fintype D] [DecidableEq D] {I : Type} [Fintype I] [DecidableEq I]

def batchEmbedding (A : Type*) {X Y Z : Type*} (f : X ↪ Y × Z) : A × X ↪ (A × Y) × Z :=
  ((Function.Embedding.refl A).prodMap f).trans (Equiv.prodAssoc A Y Z).symm.toEmbedding

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyLift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running scalar circuits on quadratic coordinates of jet-valued rows -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators

noncomputable section

variable {R S A I O T : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra S A]

/-- Evaluation is the sum of monomials in the coefficient and jet generators. -/
theorem jetQuotientValue_eq_sum (m : S[X]) {e h : ℕ} (x : JetArray S e h) :
    jetQuotientValue m x = ∑ t : Fin h × Fin e, algebraMap S (JetQuotient m h) (x t) *
      (algebraMap (AdjoinRoot m) _ (AdjoinRoot.root m ^ t.2.val) *
        AdjoinRoot.root (X ^ h) ^ t.1.val) := by
  simp only [jetQuotientValue, jetBivariate, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_sum,
    ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    IsScalarTower.algebraMap_apply S (AdjoinRoot m) (JetQuotient m h), AdjoinRoot.algebraMap_eq,
    mul_assoc]

/-- Evaluating a rectangular coefficient array in the iterated quotient is linear
over the ground ring, for any coefficient modulus and jet height. -/
def jetQuotientLinear (m : S[X]) (e h : ℕ) : JetArray S e h →ₗ[S] JetQuotient m h where
  toFun := jetQuotientValue m
  map_add' x y := by
    simp only [jetQuotientValue_eq_sum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    change jetQuotientValue m (fun t => a * x t) = a • jetQuotientValue m x
    simp only [jetQuotientValue_eq_sum, Algebra.smul_def, Finset.mul_sum, map_mul, mul_assoc]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The operand basis of a quadratic jet algebra

The three power coordinates are ordered exactly as the operand encoder reads them.
In this basis the fixed-jet circuits realize the multiplication matrices used in
the restriction of each monomial layer.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial Module

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {m : S[X]} {e h : ℕ}

def quadraticArrayLinear (η : S) (e h : ℕ) :
    (((Fin h × Fin e) × Fin 2) → R) →ₗ[R] JetArray S e h where
  toFun x := quadraticJetArray (algebraMap R S) η (fun i => x (i,0)) (fun i => x (i,1))
  map_add' x y := by ext i; simp [quadraticJetArray, mul_add] <;> ring
  map_smul' a x := by ext i; simp [quadraticJetArray, Algebra.smul_def] <;> ring

theorem quadraticArrayLinear_bijective (η : S)
    (hb : Function.Bijective (fun t : Fin 2 → R => algebraMap R S (t 0) + η * algebraMap R S (t 1))) :
    Function.Bijective (quadraticArrayLinear (R := R) η e h) := by
  constructor
  · intro x y hxy
    funext ⟨i,q⟩
    exact congrFun (hb.injective (a₁ := fun d => x (i,d)) (a₂ := fun d => y (i,d))
      (congrFun hxy i)) q
  · intro y
    choose x hx using fun i => hb.surjective (y i)
    exact ⟨fun i => x i.1 i.2, funext hx⟩

/-- The basis indexed by jet degree, coefficient degree, and quadratic coordinate. -/
def jetOperandBasis (η : S) (hb : Function.Bijective
    (fun t : Fin 2 → R => algebraMap R S (t 0) + η * algebraMap R S (t 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (h : ℕ) :
    Basis ((Fin h × Fin e) × Fin 2) R (JetQuotient m h) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective
    (((jetQuotientLinear m e h).restrictScalars R).comp (quadraticArrayLinear η e h))
    ((jetQuotientValue_bijective hm hd he).comp (quadraticArrayLinear_bijective η hb))).symm

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_JetOccupiedGridCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a family of occupied axis words in jet coordinates

The axes may have different input and output labels. Their square occupied
words synchronize after relabeling, using one common workspace whose size
is proportional to the entire grid. Rewiring the compiled circuit recovers
exactly the input and output labels of the tensor of the rectangular matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Polynomial Matrix

/-- Base-ring cost of a synchronized tensor with space ratio `c` and local depth `d`. -/
noncomputable def occupiedGridJetCost (β C : ℝ) (c d N e h s : ℕ) : ℝ :=
  let D := fiberDepthFactor c * d
  let V : ℝ := c*N
  D * (V*(40*e*h*convolutionEnvelope s) + (2*e*h)*(C*V*(1+Real.logb 2 V)^β))

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedRationals
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rationals with protected denominators

For a finite family of primes, the protected ring consists of the rationals
whose reduced denominator is coprime to every member. It contains the dyadic
rationals when all protected primes are odd. A maximal ideal is determined by
the characteristic of its residue field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Rational numbers with reduced denominator coprime to each member of `L`. -/
def protectedRationals (L : Finset ℕ) : Subring ℚ where
  carrier := {q | ∀ p ∈ L, p.Coprime q.den}
  zero_mem' _ _ := by simp
  one_mem' _ _ := by simp
  neg_mem' h p hp := by simpa using h p hp
  add_mem' {a b} ha hb p hp :=
    ((ha p hp).mul_right (hb p hp)).coprime_dvd_right (Rat.add_den_dvd a b)
  mul_mem' {a b} ha hb p hp :=
    ((ha p hp).mul_right (hb p hp)).coprime_dvd_right (Rat.mul_den_dvd a b)

variable {L : Finset ℕ}

@[simp] theorem mem_protectedRationals {q : ℚ} :
    q ∈ protectedRationals L ↔ ∀ p ∈ L, p.Coprime q.den := Iff.rfl

/-- Inverting any allowed nonzero denominator stays in the protected ring. -/
theorem inv_natCast_mem_protectedRationals {d : ℕ} (hd : d ≠ 0) (hc : ∀ p ∈ L, p.Coprime d) :
    (d : ℚ)⁻¹ ∈ protectedRationals L := by
  intro p hp
  simpa [Rat.den_inv_of_ne_zero (by exact_mod_cast hd : (d : ℚ) ≠ 0)] using hc p hp

theorem isUnit_natCast_protectedRationals {d : ℕ} (hd : d ≠ 0) (hc : ∀ p ∈ L, p.Coprime d) :
    IsUnit (d : protectedRationals L) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(d : ℚ)⁻¹, inv_natCast_mem_protectedRationals hd hc⟩, Subtype.ext ?_⟩
  change (d : ℚ) * (d : ℚ)⁻¹ = 1
  exact mul_inv_cancel₀ (by exact_mod_cast hd)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionCyclotomicNodes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclotomic evaluation nodes over the two-local coefficient ring

The cyclotomic polynomial is imposed as a monic relation over a base which can already
contain roots of unity. Primitivity is checked in residue fields. Consequently distinct
nodes of each Fourier transform have unit differences, including after adjoining the jet
parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {R : Type*} [CommRing R] {M m : ℕ}

/-- A cyclotomic zero of invertible order has exact order in every field image. -/
theorem primitiveRoot_map_of_cyclotomic {K : Type*} [Field K] (f : R →+* K) {ξ : R}
    (hξ : (cyclotomic M R).IsRoot ξ) (hu : IsUnit (M : R)) : IsPrimitiveRoot (f ξ) M := by
  let : NeZero (M : K) := ⟨by simpa using (hu.map f).ne_zero⟩
  apply isRoot_cyclotomic_iff.mp
  change (cyclotomic M K).eval (f ξ) = 0
  rw [cyclotomic.eval_apply, hξ.eq_zero, map_zero]

/-- The powered cyclotomic coordinate gives all nodes of the divisor-length transform.
Distinct powers differ by units, without a domain assumption on the cyclotomic algebra. -/
theorem cyclotomicNodePowers {ξ : R} (hξ : (cyclotomic M R).IsRoot ξ)
    (hM : 0 < M) (hu : IsUnit (M : R)) (hm : m ∣ M) :
    (ξ ^ (M/m)) ^ m = 1 ∧
      ∀ i j : Fin m, i ≠ j → IsUnit ((ξ^(M/m))^i.val - (ξ^(M/m))^j.val) := by
  have hprod : M/m*m = M := Nat.div_mul_cancel hm
  constructor
  · rw [← pow_mul, hprod]
    exact isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors.mpr ⟨dvd_rfl, hM.ne'⟩) hξ
  · intro i j hij
    by_contra h
    obtain ⟨I, hI, hi⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
    let := hI
    let := Ideal.Quotient.field I
    let f := Ideal.Quotient.mk I
    have hprim := (primitiveRoot_map_of_cyclotomic f hξ hu).pow hM hprod.symm
    have he : f ((ξ^(M/m))^i.val - (ξ^(M/m))^j.val) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hi
    simp only [map_sub, map_pow, sub_eq_zero] at he
    exact hij (Fin.ext (hprim.pow_inj i.isLt j.isLt he))

/-- The cyclotomic coefficient algebra `𝒪` in the integral descent. -/
abbrev CyclotomicCoefficients (S : Type*) [CommRing S] (M : ℕ) := AdjoinRoot (cyclotomic M S)

/-- The image of the adjoined cyclotomic coordinate satisfies its defining polynomial
over any target ring. -/
theorem cyclotomicCoordinate_isRoot (S : Type*) [CommRing S] (M : ℕ)
    (f : CyclotomicCoefficients S M →+* R) :
    (cyclotomic M R).IsRoot (f (AdjoinRoot.root (cyclotomic M S))) := by
  have hx := AdjoinRoot.isRoot_root (cyclotomic M S)
  rw [map_cyclotomic] at hx
  change (cyclotomic M R).eval (f _) = 0
  rw [cyclotomic.eval_apply, hx.eq_zero, map_zero]

/-- The two-local base and its quadratic order in the primitive cube root. -/
abbrev TwoLocalBase := protectedRationals {2}
abbrev TwoLocalQuadratic := CyclotomicCoefficients TwoLocalBase 3

/-- The length-`h` jet over the manuscript's two successive cyclotomic algebras. -/
abbrev IntegralJet (M h : ℕ) := AdjoinRoot ((X : (CyclotomicCoefficients TwoLocalQuadratic M)[X]) ^ h)

noncomputable section

/-- Cyclotomic coordinate in the finite jet. -/
def jetCyclotomicCoordinate (M h : ℕ) : IntegralJet M h :=
  algebraMap (CyclotomicCoefficients TwoLocalQuadratic M) (IntegralJet M h)
    (AdjoinRoot.root (cyclotomic M TwoLocalQuadratic))

/-- The primitive cubic generator of the first (quadratic) extension, viewed in the jet. -/
def jetCubeRoot (M h : ℕ) : IntegralJet M h :=
  ((algebraMap (CyclotomicCoefficients TwoLocalQuadratic M) (IntegralJet M h)).comp
    (algebraMap TwoLocalQuadratic (CyclotomicCoefficients TwoLocalQuadratic M)))
    (AdjoinRoot.root (cyclotomic 3 TwoLocalBase))

end

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CyclicEigenbasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier projectors for a cyclic automorphism over a ring

Unit differences of the powers of the root give character orthogonality even
over rings with zero divisors. The normalized sums project onto the individual
eigenspaces and sum to the identity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset
open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem cyclicRoot_pow {m : ℕ} (u : Rˣ) (hu : u ^ m = 1) (j : ℕ) :
    (u ^ j) ^ m = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]

/-- Orthogonality of two powers of a root with unit eigenvalue differences. -/
theorem cyclicCharacter_orthogonal {m : ℕ} (u : Rˣ) (hu : u ^ m = 1)
    (hsep : ∀ i j : Fin m, i ≠ j → IsUnit ((u : R)^i.val - (u : R)^j.val))
    (i j : Fin m) :
    (∑ t : Fin m, (↑((u ^ i.val)⁻¹) : R)^t.val * (↑(u ^ j.val) : R)^t.val) =
      if i = j then (m : R) else 0 := by
  simp_rw [← mul_pow, ← Units.val_mul]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hij : i = j
  · subst j
    simp
  · rw [ite_eq_right hij]
    let v := (u^i.val)⁻¹ * u^j.val
    have hv : v ^ m = 1 := by
      simp only [v, mul_pow, inv_pow, cyclicRoot_pow u hu, inv_one, one_mul]
    have hd : IsUnit ((v : R) - 1) := by
      have he : (v : R) - 1 = (↑((u^i.val)⁻¹) : R) * ((u : R)^j.val - (u : R)^i.val) := by
        rw [mul_sub]
        simp only [v, Units.val_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul]
      rw [he]
      exact ((u^i.val)⁻¹).isUnit.mul (hsep j i (Ne.symm hij))
    apply hd.mul_right_cancel
    rw [zero_mul, geom_sum_mul, ← Units.val_pow_eq_pow_val, hv, Units.val_one, sub_self]

/-- The unnormalized Fourier operator with frequency `j` of a cyclic action. -/
def cyclicSpectralSum (σ : Module.End R M) (u : Rˣ) (m j : ℕ) : Module.End R M :=
  ∑ t : Fin m, (↑((u ^ j)⁻¹) : R)^t.val • σ^t.val

/-- Fourier projection after dividing by the order of the cycle. -/
noncomputable def cyclicProjector (σ : Module.End R M) (u : Rˣ) {m : ℕ} (hm : IsUnit (m:R))
    (j : Fin m) : Module.End R M :=
  (↑(hm.unit⁻¹) : R) • cyclicSpectralSum σ u m j.val

/-- The Fourier operator takes values in the corresponding eigenspace. -/
theorem cyclicSpectralSum_eigen {m j : ℕ} (σ : Module.End R M) (u : Rˣ)
    (hσ : σ^m = 1) (hu : u^m = 1) :
    σ * cyclicSpectralSum σ u m j = (u : R)^j • cyclicSpectralSum σ u m j := by
  let a := u ^ j
  let v : Module.End R M := (↑(a⁻¹) : R) • σ
  have hv : v^m = 1 := by
    rw [smul_pow, ← Units.val_pow_eq_pow_val, inv_pow, cyclicRoot_pow u hu, inv_one,
      hσ, Units.val_one, one_smul]
  have hs : cyclicSpectralSum σ u m j = ∑ t ∈ range m, v^t := by
    simp only [cyclicSpectralSum, v, smul_pow, a]
    exact Fin.sum_univ_eq_sum_range (fun t : ℕ => (↑((u^j)⁻¹) : R)^t • σ^t) m
  have he := mul_geom_sum v m
  rw [hv, sub_self, sub_mul, one_mul, sub_eq_zero, ← hs] at he
  have h := congrArg (fun A : Module.End R M => (a : R) • A) he
  simp only [v, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul] at h
  exact h

theorem end_pow_on_eigen (σ : Module.End R M) (v : R) (x : M) (hx : σ x = v • x)
    (t : ℕ) : (σ^t) x = v^t • x := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hx, smul_smul, pow_succ]

/-- Projecting an eigenvector gives the vector at its own frequency and zero
at each other frequency. -/
theorem cyclicProjector_apply_eigen {m : ℕ} (σ : Module.End R M) (u : Rˣ) (hu : u^m = 1)
    (hm : IsUnit (m:R)) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (i j : Fin m) (x : M) (hx : σ x = (u:R)^j.val • x) :
    cyclicProjector σ u hm i x = if i = j then x else 0 := by
  simp only [cyclicProjector, cyclicSpectralSum, LinearMap.smul_apply, LinearMap.sum_apply,
    end_pow_on_eigen σ _ x hx, smul_smul, ← Finset.sum_smul]
  rw [← Units.val_pow_eq_pow_val u j.val, cyclicCharacter_orthogonal u hu hs]
  by_cases hij : i = j
  · have hunit : (↑hm.unit⁻¹ : R) * m = 1 := hm.unit.inv_mul
    simp only [hij, ite_true, if_true, hunit, one_smul]
  · simp [hij]

/-- Summing over all Fourier frequencies reconstructs the original vector. -/
theorem sum_cyclicProjector {m : ℕ} (σ : Module.End R M) (u : Rˣ) (hmpos : 0 < m)
    (hu : u^m = 1) (hm : IsUnit (m:R))
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ∑ j : Fin m, cyclicProjector σ u hm j = 1 := by
  let z : Fin m := ⟨0, hmpos⟩
  have hswap (j t : ℕ) : (↑((u^j)⁻¹) : R)^t = (↑((u^t)⁻¹) : R)^j := by
    simp only [← Units.val_pow_eq_pow_val, ← inv_pow, ← pow_mul, Nat.mul_comm j t]
  have hsum (t : Fin m) :
      ∑ j : Fin m, (↑((u^j.val)⁻¹) : R)^t.val = if t = z then (m:R) else 0 := by
    simpa only [z, pow_zero, Units.val_one, one_pow, mul_one, hswap t.val] using
      cyclicCharacter_orthogonal u hu hs t z
  have hunit : (↑hm.unit⁻¹ : R) * m = 1 := hm.unit.inv_mul
  simp only [cyclicProjector, cyclicSpectralSum, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hsum, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, if_true, z, pow_zero, smul_smul, hunit, one_smul]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CyclicOrbitBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier bases of free cyclic orbits

On a basis consisting of cycles of the same length, Fourier transformation
gives one basis vector from each orbit in each eigenspace. Two orbits give
the pair of vectors in the prime-axis construction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Module Submodule
open scoped BigOperators

variable {R M C : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ}

/-- Fourier vector on the orbit `c` at the frequency `j`. -/
noncomputable def orbitFourier (b : Basis (C × Fin m) R M) (u : Rˣ) (c : C) (j : Fin m) : M :=
  ∑ t : Fin m, (↑((u^j.val)⁻¹) : R)^t.val • b (c,t)

/-- A linear map carrying one cycle to another carries their Fourier
vectors into one another. In particular the prime-axis involution swaps them. -/
theorem map_orbitFourier (b : Basis (C × Fin m) R M) (u : Rˣ) (τ : Module.End R M)
    {c c' : C} (ht : ∀ t, τ (b (c,t)) = b (c',t)) (j : Fin m) :
    τ (orbitFourier b u c j) = orbitFourier b u c' j := by
  simp only [orbitFourier, map_sum, map_smul, ht]

theorem orbitFourier_eq_sum (b : Basis (C × Fin m) R M) (u : Rˣ) (σ : Module.End R M)
    (v : C → M) (horbit : ∀ c (t : Fin m), (σ^t.val) (v c) = b (c,t))
    (c : C) (j : Fin m) :
    orbitFourier b u c j = cyclicSpectralSum σ u m j.val (v c) := by
  simp only [orbitFourier, cyclicSpectralSum, LinearMap.sum_apply, LinearMap.smul_apply, horbit]

theorem orbitFourier_eigen (b : Basis (C × Fin m) R M) (u : Rˣ) (σ : Module.End R M)
    (hu : u^m = 1) (hσ : σ^m = 1)
    (v : C → M) (horbit : ∀ c (t : Fin m), (σ^t.val) (v c) = b (c,t))
    (c : C) (j : Fin m) :
    σ (orbitFourier b u c j) = (u:R)^j.val • orbitFourier b u c j := by
  rw [orbitFourier_eq_sum b u σ v horbit]
  exact LinearMap.congr_fun (cyclicSpectralSum_eigen _ _ hσ hu) _

theorem orbitFourier_coord_zero [DecidableEq C] (b : Basis (C × Fin m) R M) (u : Rˣ)
    (hmpos : 0 < m) (c c' : C) (j : Fin m) :
    b.coord (c,⟨0,hmpos⟩) (orbitFourier b u c' j) = if c' = c then 1 else 0 := by
  classical
  simp only [orbitFourier, map_sum, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single (⟨0,hmpos⟩ : Fin m)]
  · simp [Prod.ext_iff]
  · intro t _ ht
    simp [Prod.ext_iff, ht]
  · simp

variable [Fintype C]

/-- The orbit Fourier vectors form a basis simultaneously across all the
orbits and frequencies. -/
theorem exists_orbitFourier_basis (b : Basis (C × Fin m) R M) (u : Rˣ) (σ : Module.End R M)
    (hmpos : 0 < m) (hm : IsUnit (m:R)) (hu : u^m = 1) (hσ : σ^m = 1)
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (v : C → M) (horbit : ∀ c (t : Fin m), (σ^t.val) (v c) = b (c,t)) :
    ∃ e : Basis (C × Fin m) R M, ∀ c j, e (c,j) = orbitFourier b u c j := by
  classical
  let γ (a : C × Fin m) := orbitFourier b u a.1 a.2
  have hγ (a : C × Fin m) := orbitFourier_eigen b u σ hu hσ v horbit a.1 a.2
  have hli : LinearIndependent R γ := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf a
    obtain ⟨c,j⟩ := a
    let row := (b.coord (c,⟨0,hmpos⟩)).comp (cyclicProjector σ u hm j)
    have hrow (a : C × Fin m) : row (γ a) = if a = (c,j) then 1 else 0 := by
      obtain ⟨c',j'⟩ := a
      change (b.coord _) (cyclicProjector σ u hm j (orbitFourier b u c' j')) = _
      rw [cyclicProjector_apply_eigen σ u hu hm hs _ _ _ (hγ (c',j'))]
      by_cases hj : j = j'
      · subst j'
        simpa [Prod.ext_iff] using orbitFourier_coord_zero b u hmpos c c' j
      · simp [hj, Ne.symm hj, Prod.ext_iff]
    have he := congrArg row hf
    simpa only [map_sum, map_smul, map_zero, hrow, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true] using he
  have hsp : ⊤ ≤ span R (Set.range γ) := by
    rw [← b.span_eq]
    apply span_le.mpr
    rintro x ⟨⟨c,t⟩,rfl⟩
    have he := LinearMap.congr_fun (sum_cyclicProjector σ u hmpos hu hm hs) (v c)
    simp only [LinearMap.sum_apply, cyclicProjector, LinearMap.smul_apply, Module.End.one_apply,
      ← orbitFourier_eq_sum b u σ v horbit] at he
    rw [← horbit c t, ← he, map_sum]
    apply sum_mem
    intro j _
    rw [map_smul]
    apply smul_mem
    have hpow (k : ℕ) : (σ^k) (γ (c,j)) = ((u:R)^j.val)^k • γ (c,j) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hγ (c,j), smul_smul, pow_succ]
    change (σ^t.val) (γ (c,j)) ∈ _
    rw [hpow]
    exact smul_mem _ _ (subset_span ⟨(c,j),rfl⟩)
  exact ⟨Basis.mk hli hsp, fun _ _ => Basis.mk_apply _ _ _⟩

/-- The vectors at one frequency span exactly that eigenspace. Thus when
there are two cyclic orbits the two displayed vectors give its basis. -/
theorem eigenspace_eq_span_orbitFourier (b : Basis (C × Fin m) R M) (u : Rˣ)
    (σ : Module.End R M) (hmpos : 0 < m) (hm : IsUnit (m:R)) (hu : u^m = 1) (hσ : σ^m = 1)
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (v : C → M) (horbit : ∀ c (t : Fin m), (σ^t.val) (v c) = b (c,t)) (j : Fin m) :
    σ.eigenspace ((u:R)^j.val) = span R (Set.range (fun c => orbitFourier b u c j)) := by
  obtain ⟨e, he⟩ := exists_orbitFourier_basis b u σ hmpos hm hu hσ hs v horbit
  have heig (c : C) (i : Fin m) := orbitFourier_eigen b u σ hu hσ v horbit c i
  apply le_antisymm
  · intro x hx
    have hPx := cyclicProjector_apply_eigen σ u hu hm hs j j x (Module.End.mem_eigenspace_iff.mp hx)
    simp only [ite_true, if_true] at hPx
    have hexp := congrArg (cyclicProjector σ u hm j) (e.sum_repr x)
    rw [hPx, map_sum] at hexp
    rw [← hexp]
    apply sum_mem
    rintro ⟨c,i⟩ _
    rw [map_smul, he, cyclicProjector_apply_eigen σ u hu hm hs j i _ (heig c i)]
    apply smul_mem
    split_ifs with h
    · subst i
      exact subset_span ⟨c,rfl⟩
    · exact zero_mem _
  · apply span_le.mpr
    rintro x ⟨c,rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (heig c j)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoPrimeBlockBasis
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frequency blocks in the two-orbit prime-axis change of basis

A basis of eigenvectors determines an internal sum of the frequency modules.
Their bases can therefore be changed independently. The off-frequency
coordinates vanish in both directions over rings with separated roots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module Submodule

variable {R M T C : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ}

/-- The frequency modules of a split cyclic action give an internal direct sum. -/
theorem cyclicEigen_isInternal (σ : Module.End R M) (u : Rˣ)
    (hu : u ^ m = 1) (hm : IsUnit (m : R))
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u : R)^i.val - (u : R)^j.val))
    (b : Basis (C × Fin m) R M)
    (hb : ∀ c j, σ (b (c,j)) = (u : R)^j.val • b (c,j)) :
    DirectSum.IsInternal (fun j : Fin m => σ.eigenspace ((u : R)^j.val)) := by
  classical
  let E (j : Fin m) := σ.eigenspace ((u : R)^j.val)
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    let P := cyclicProjector σ u hm i
    have hk : (⨆ (j : Fin m) (_ : j ≠ i), E j) ≤ P.ker := by
      refine iSup_le fun j => iSup_le fun hj y hy => ?_
      apply LinearMap.mem_ker.mpr
      exact (cyclicProjector_apply_eigen σ u hu hm hs i j y
        (Module.End.mem_eigenspace_iff.mp hy)).trans (ite_eq_right hj.symm)
    have hfix := cyclicProjector_apply_eigen σ u hu hm hs i i x
      (Module.End.mem_eigenspace_iff.mp hx)
    exact (show P x = x by simpa [P] using hfix).symm.trans (LinearMap.mem_ker.mp (hk hy))
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨c,j⟩,rfl⟩
    exact (le_iSup E j) (Module.End.mem_eigenspace_iff.mpr (hb c j))

/-- Collecting a basis from each frequency yields the Cartesian-indexed global basis. -/
theorem exists_cyclicEigen_basis (σ : Module.End R M) (u : Rˣ)
    (hu : u ^ m = 1) (hm : IsUnit (m : R))
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u : R)^i.val - (u : R)^j.val))
    (b : Basis (C × Fin m) R M)
    (hb : ∀ c j, σ (b (c,j)) = (u : R)^j.val • b (c,j))
    (v : ∀ j : Fin m, Basis T R (σ.eigenspace ((u : R)^j.val))) :
    ∃ e : Basis (T × Fin m) R M, ∀ t j, e (t,j) = (v j t : M) := by
  classical
  let h := cyclicEigen_isInternal σ u hu hm hs b hb
  let equiv := (Equiv.sigmaEquivProd (Fin m) T).trans (Equiv.prodComm _ _)
  exact ⟨(h.collectedBasis v).reindex equiv, fun t j => by
    rw [Basis.reindex_apply, DirectSum.IsInternal.collectedBasis_coe]; rfl⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_QuadraticPeriods
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two-orbit quadratic period on a prime axis

For a prime congruent to three modulo four, count ordered pairs consisting
of a nonzero square and a nonsquare with prescribed sum. Computing the
counts over the integers allows the period relation to specialize even
in rings where two fails to be invertible.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def residueCount (ε : ℤ) (x : F) : ℤ := if quadraticChar F x = ε then 1 else 0

def indicatorConvolution (f g : F → ℤ) (t : F) : ℤ := ∑ x, f x * g (t-x)

omit [DecidableEq F] in
theorem indicatorConvolution_comm (f g : F → ℤ) (t : F) :
    indicatorConvolution f g t = indicatorConvolution g f t := by
  exact Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun x => by simp [Equiv.subLeft, mul_comm])

theorem doubled_residue_counts (x : F) :
    2 * residueCount 1 x = (1 : MulChar F ℤ) x + quadraticChar F x ∧
    2 * residueCount (-1) x = (1 : MulChar F ℤ) x - quadraticChar F x := by
  by_cases hx : x = 0
  · simp [hx, residueCount, MulChar.map_zero]
  rcases quadraticChar_dichotomy hx with h | h <;>
    norm_num [residueCount, h, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

theorem four_mixed_pairs (t : F) :
    4 * indicatorConvolution (residueCount 1) (residueCount (-1)) t =
      indicatorConvolution (1 : MulChar F ℤ) (1 : MulChar F ℤ) t -
      indicatorConvolution (quadraticChar F) (quadraticChar F) t := by
  have heq : 4 * indicatorConvolution (residueCount 1) (residueCount (-1)) t =
      indicatorConvolution (1 : MulChar F ℤ) (1 : MulChar F ℤ) t -
      indicatorConvolution (1 : MulChar F ℤ) (quadraticChar F) t +
      indicatorConvolution (quadraticChar F) (1 : MulChar F ℤ) t -
      indicatorConvolution (quadraticChar F) (quadraticChar F) t := by
    unfold indicatorConvolution
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h := congrArg₂ (· * ·) (doubled_residue_counts x).1 (doubled_residue_counts (t-x)).2
    linear_combination h
  rw [indicatorConvolution_comm (quadraticChar F) (1 : MulChar F ℤ)] at heq
  linarith only [heq]

omit [DecidableEq F] in
theorem mulChar_convolution (χ φ : MulChar F ℤ) {t : F} (ht : t ≠ 0) :
    indicatorConvolution χ φ t = (χ t * φ t) * jacobiSum χ φ := by
  simp only [indicatorConvolution, jacobiSum, mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ t ht)
  intro y
  change χ t * φ t * (χ y * φ (1-y)) = χ (t*y) * φ (t - t*y)
  rw [show t - t*y = t*(1-y) by ring, map_mul, map_mul]
  ring

theorem trivial_convolution_zero :
    indicatorConvolution (1 : MulChar F ℤ) (1 : MulChar F ℤ) 0 = (Fintype.card F : ℤ)-1 := by
  have h (x : F) : (1 : MulChar F ℤ) x * (1 : MulChar F ℤ) (0-x) = (1 : MulChar F ℤ) x := by
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    · simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hx))]
  simp only [indicatorConvolution, h, MulChar.sum_one_eq_card_units, Fintype.card_units,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem quadratic_convolution_zero (hneg : quadraticChar F (-1) = -1) :
    indicatorConvolution (quadraticChar F) (quadraticChar F) 0 = -((Fintype.card F : ℤ) - 1) := by
  have h (x : F) : quadraticChar F x * quadraticChar F (0-x) = -(1 : MulChar F ℤ) x := by
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    · rw [zero_sub, ← neg_one_mul x, map_mul, hneg, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
      nlinarith only [quadraticChar_sq_one hx]
  simp only [indicatorConvolution, h, sum_neg_distrib, MulChar.sum_one_eq_card_units,
    Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Integer multiplicity of a sum of one nonzero square and one nonsquare
in a prime field congruent to three modulo four. -/
theorem square_nonsquare_sum_count {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (t : ZMod p) :
    (∑ x : ZMod p, (if quadraticChar (ZMod p) x = 1 then 1 else 0 : ℤ) *
      (if quadraticChar (ZMod p) (t-x) = -1 then 1 else 0 : ℤ)) =
      if t = 0 then ((p-1)/2 : ℕ) else ((p-3)/4 : ℕ) := by
  let F := ZMod p
  have hneg : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr (by
    rw [FiniteField.isSquare_neg_one_iff]
    simpa [F, ZMod.card] using hp)
  have h := four_mixed_pairs t
  change indicatorConvolution (residueCount 1) (residueCount (-1)) t = _
  by_cases ht : t = 0
  · subst t
    rw [trivial_convolution_zero, quadratic_convolution_zero hneg, ZMod.card] at h
    simp only [ite_true, if_true]
    omega
  · rw [mulChar_convolution _ _ ht, mulChar_convolution _ _ ht, jacobiSum_one_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ht), one_mul,
      ← pow_two, quadraticChar_sq_one ht, one_mul] at h
    have hneq := quadraticChar_ne_one (F := F) (by rw [show ringChar F = p from ZMod.ringChar_zmod_n p]; omega)
    have hj := jacobiSum_nontrivial_inv hneq
    rw [(quadraticChar_isQuadratic F).inv, hneg] at hj
    rw [hj, ZMod.card] at h
    simp only [ite_eq_right ht]
    omega

variable {R : Type*} [CommRing R]

/-- Sum of the powers on the square (`ε=1`) or nonsquare (`ε=-1`) orbit. -/
def quadraticPeriod (ψ : AddChar F R) (ε : ℤ) : R :=
  ∑ x, (residueCount ε x : R) * ψ x

theorem quadraticPeriod_eq_sum (ψ : AddChar F R) (ε : ℤ) :
    quadraticPeriod ψ ε = ∑ x, if quadraticChar F x = ε then ψ x else 0 := by
  simp [quadraticPeriod, residueCount, apply_ite, ite_mul]

omit [DecidableEq F] in
theorem period_convolution (ψ : AddChar F R) (f g : F → ℤ) :
    (∑ x, (f x : R)*ψ x)*(∑ y, (g y : R)*ψ y) =
      ∑ t, (indicatorConvolution f g t : R)*ψ t := by
  rw [sum_mul_sum]
  have hfirst (x : F) :
      (∑ y, (f x : R)*ψ x*((g y : R)*ψ y)) =
      ∑ t, ((f x : R)*g (t-x))*ψ t := by
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro y
    change (f x : R)*ψ x*((g y : R)*ψ y) = (f x : R)*g (x+y-x)*ψ (x+y)
    rw [add_sub_cancel_left, AddChar.map_add_eq_mul]
    ring
  simp_rw [hfirst]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [indicatorConvolution, Int.cast_sum, Int.cast_mul, sum_mul]

/-- The two nonzero-residue period sums add to `-1` if all `p` powers sum to zero. -/
theorem quadraticPeriod_add (ψ : AddChar F R) (hψ : ∑ x, ψ x = 0) :
    quadraticPeriod ψ 1 + quadraticPeriod ψ (-1) = -1 := by
  have hc (x : F) : ((residueCount 1 x : R) + residueCount (-1) x) =
      if x = 0 then 0 else 1 := by
    by_cases hx : x = 0
    · simp [residueCount, hx]
    rcases quadraticChar_dichotomy hx with h | h <;> norm_num [residueCount, h, hx]
  rw [quadraticPeriod, quadraticPeriod, ← sum_add_distrib]
  simp_rw [← add_mul, hc]
  have ht : (∑ x, (if x = 0 then (0:R) else 1) * ψ x) =
      (∑ x, ψ x) - ∑ x, if x = 0 then ψ x else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x = 0 <;> simp [hx]
  rw [ht, hψ]
  simp

/-- The product `U τ(U)` of the two Gaussian periods is `(p+1)/4` in
any commutative coefficient ring. No division by two in that ring is used. -/
theorem quadraticPeriod_mul {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (ψ : AddChar (ZMod p) R) (hψ : ∑ x, ψ x = 0) :
    quadraticPeriod ψ 1 * quadraticPeriod ψ (-1) = (((p+1)/4 : ℕ) : R) := by
  let m := (p-3)/4
  let ρ := (p+1)/4
  have hm : (p-1)/2 = ρ+m := by dsimp [ρ,m]; omega
  rw [quadraticPeriod, quadraticPeriod, period_convolution]
  have hc (t : ZMod p) :
      (indicatorConvolution (residueCount 1) (residueCount (-1)) t : R) * ψ t =
      (m : R)*ψ t + (if t = 0 then (ρ : R)*ψ t else 0) := by
    have h := square_nonsquare_sum_count hp t
    change indicatorConvolution (residueCount 1) (residueCount (-1)) t = _ at h
    rw [h]
    by_cases ht : t = 0
    · rw [ite_eq_left ht, ite_eq_left ht, hm, Int.cast_natCast, Nat.cast_add, add_mul, add_comm]
    · rw [ite_eq_right ht, ite_eq_right ht, Int.cast_natCast, add_zero]
  simp_rw [hc]
  rw [sum_add_distrib, ← mul_sum, hψ, mul_zero, zero_add]
  simp [ρ]

/-- The quadratic defining equation in the positive prime-axis algebra. -/
theorem quadraticPeriod_equation {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (ψ : AddChar (ZMod p) R) (hψ : ∑ x, ψ x = 0) :
    (quadraticPeriod ψ 1)^2 + quadraticPeriod ψ 1 + (((p+1)/4 : ℕ) : R) = 0 := by
  have hsum := quadraticPeriod_add ψ hψ
  have hmul := quadraticPeriod_mul hp ψ hψ
  linear_combination (quadraticPeriod ψ 1) * hsum - hmul

section CyclotomicAxis

open Polynomial

variable (R) (p : ℕ) [Fact p.Prime]

theorem primeAxis_power_sum :
    ∑ j ∈ Finset.range p, AdjoinRoot.root (cyclotomic p R) ^ j = 0 := by
  have h := AdjoinRoot.aeval_eq (f := cyclotomic p R) (cyclotomic p R)
  rw [AdjoinRoot.mk_self] at h
  conv at h => lhs; arg 2; rw [cyclotomic_prime R p]
  simpa using h

theorem primeAxis_pow :
    AdjoinRoot.root (cyclotomic p R) ^ p = 1 := by
  have h := geom_sum_mul (AdjoinRoot.root (cyclotomic p R)) p
  rw [primeAxis_power_sum, zero_mul] at h
  exact sub_eq_zero.mp h.symm

/-- Powers of the universal class of `X` in `R[X]/Φₚ`, as an additive
character of the cyclic address group. -/
noncomputable def primeAxisCharacter : AddChar (ZMod p) (AdjoinRoot (cyclotomic p R)) :=
  AddChar.zmodChar p (primeAxis_pow R p)

theorem primeAxisCharacter_sum : ∑ j, primeAxisCharacter R p j = 0 := by
  rw [← (ZMod.finEquiv p).toEquiv.sum_comp (primeAxisCharacter R p)]
  convert primeAxis_power_sum R p using 1
  all_goals try with_reducible_and_instances rfl
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change AdjoinRoot.root (cyclotomic p R) ^ ((ZMod.finEquiv p j).val) = AdjoinRoot.root (cyclotomic p R) ^ j.val
  congr 1
  cases p with
  | zero => cases (Fact.out : Nat.Prime 0).ne_zero rfl
  | succ p => rfl

/-- The prime-axis quadratic relation in the actual quotient `R[X]/Φₚ`,
including coefficient rings of characteristic two. -/
theorem primeAxis_square_period (hp : p % 4 = 3) :
    let U := quadraticPeriod (primeAxisCharacter R p) 1
    U^2 + U + (((p+1)/4 : ℕ) : AdjoinRoot (cyclotomic p R)) = 0 :=
  quadraticPeriod_equation hp _ (primeAxisCharacter_sum R p)

end CyclotomicAxis

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAxisAction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exponent automorphisms on the nonscalar factor of a prime axis

For every commutative coefficient ring the unit residues act on
`R[X]/Φₚ` by exponent multiplication. Inversion exchanges the two
quadratic periods when the prime is three modulo four.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]

theorem primeAxisCharacter_one :
    primeAxisCharacter R p 1 = AdjoinRoot.root (cyclotomic p R) := by
  change AdjoinRoot.root (cyclotomic p R) ^ (1 : ZMod p).val = _
  rw [ZMod.val_one, pow_one]

theorem primeAxisCharacter_pow (i : ZMod p) (k : ℕ) :
    primeAxisCharacter R p i ^ k = primeAxisCharacter R p (i*k) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

theorem equiv_val_fin (j : Fin p) : (ZMod.finEquiv p j).val = j.val := by
  cases p with
  | zero => exact j.elim0
  | succ _ => rfl

theorem primeAxis_eval (u : (ZMod p)ˣ) :
    (cyclotomic p R).eval₂ (algebraMap R (AdjoinRoot (cyclotomic p R))) (primeAxisCharacter R p u) = 0 := by
  conv => lhs; arg 3; rw [cyclotomic_prime R p]
  rw [eval₂_finsetSum]
  simp only [eval₂_pow, eval₂_X, primeAxisCharacter_pow]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ x : ZMod p, primeAxisCharacter R p (u.val*x) := by
      apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      intro j
      congr 2
      simpa [equiv_val_fin] using ZMod.natCast_zmod_val (ZMod.finEquiv p j)
    _ = ∑ x : ZMod p, primeAxisCharacter R p x :=
      Equiv.sum_comp (Equiv.mulLeft₀ (u : ZMod p) u.ne_zero) _
    _ = 0 := primeAxisCharacter_sum R p

noncomputable def primeAxisHom (u : (ZMod p)ˣ) :
    AdjoinRoot (cyclotomic p R) →ₐ[R] AdjoinRoot (cyclotomic p R) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (primeAxisCharacter R p u) (primeAxis_eval R p u)

theorem primeAxisHom_char (u : (ZMod p)ˣ) (i : ZMod p) :
    primeAxisHom R p u (primeAxisCharacter R p i) = primeAxisCharacter R p (u.val*i) := by
  change primeAxisHom R p u (AdjoinRoot.root _ ^ i.val) = _
  have hroot : primeAxisHom R p u (AdjoinRoot.root (cyclotomic p R)) = primeAxisCharacter R p u :=
    AdjoinRoot.liftAlgHom_root _ (Algebra.ofId R _) _ _
  rw [map_pow, hroot, primeAxisCharacter_pow, ZMod.natCast_zmod_val]

theorem primeAxisHom_inverse (u : (ZMod p)ˣ) :
    (primeAxisHom R p u).comp (primeAxisHom R p u⁻¹) = AlgHom.id R _ := by
  apply AdjoinRoot.algHom_ext
  rw [← primeAxisCharacter_one, AlgHom.comp_apply, primeAxisHom_char, primeAxisHom_char,
    mul_one, Units.mul_inv, AlgHom.id_apply]

/-- The unit `u` acts on the class of `X` as `X ↦ X^u`. -/
noncomputable def primeAxisAction (u : (ZMod p)ˣ) :
    AdjoinRoot (cyclotomic p R) ≃ₐ[R] AdjoinRoot (cyclotomic p R) :=
  AlgEquiv.ofAlgHom (primeAxisHom R p u) (primeAxisHom R p u⁻¹) (primeAxisHom_inverse R p u)
    (by simpa using primeAxisHom_inverse R p u⁻¹)

@[simp] theorem primeAxisAction_character (u : (ZMod p)ˣ) (i : ZMod p) :
    primeAxisAction R p u (primeAxisCharacter R p i) = primeAxisCharacter R p (u.val*i) :=
  primeAxisHom_char R p u i

/-- The automorphisms respect the multiplication of exponents. -/
noncomputable def primeAxisActionHom :
    (ZMod p)ˣ →* (AdjoinRoot (cyclotomic p R) ≃ₐ[R] AdjoinRoot (cyclotomic p R)) where
  toFun := primeAxisAction R p
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    rw [← primeAxisCharacter_one]
    change primeAxisAction R p 1 (primeAxisCharacter R p 1) = primeAxisCharacter R p 1
    simp
  map_mul' u v := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    rw [← primeAxisCharacter_one]
    change primeAxisAction R p (u*v) _ = primeAxisAction R p u (primeAxisAction R p v _)
    simp

theorem primeAxisAction_pow (u : (ZMod p)ˣ) (k : ℕ) :
    primeAxisAction R p u ^ k = primeAxisAction R p (u^k) :=
  ((primeAxisActionHom R p).map_pow u k).symm

/-- Inversion of the universal root interchanges the square and nonsquare periods. -/
theorem primeAxisAction_neg_period (hp : p % 4 = 3) (ε : ℤ) :
    primeAxisAction R p (-1) (quadraticPeriod (primeAxisCharacter R p) ε) =
      quadraticPeriod (primeAxisCharacter R p) (-ε) := by
  have hneg : quadraticChar (ZMod p) (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (by rw [FiniteField.isSquare_neg_one_iff]; simpa using hp)
  simp only [quadraticPeriod_eq_sum, map_sum, apply_ite, map_zero, primeAxisAction_character,
    Units.val_neg, Units.val_one, neg_one_mul]
  apply Fintype.sum_equiv (Equiv.neg (ZMod p))
  intro x
  have h : quadraticChar (ZMod p) (-x) = -quadraticChar (ZMod p) x := by
    rw [← neg_one_mul x, map_mul, hneg, neg_one_mul]
  simp [h]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAxisCosets
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed power coordinates on a prime axis

For a prime `p ≡ 3 (mod 4)`, the squares have order `(p-1)/2`. Their negatives
are the other coset. Indexing both cosets by the same powers pairs each unit
with its negative at the same position.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- A generator of the square subgroup together with the two signed power lists. -/
structure PrimeAxisCosets (p : ℕ) where
  generator : (ZMod p)ˣ
  order_generator : orderOf generator = (p-1)/2
  equiv : Bool × Fin ((p-1)/2) ≃ (ZMod p)ˣ
  equiv_false (t : Fin ((p-1)/2)) : equiv (false, t) = generator ^ t.val
  equiv_true (t : Fin ((p-1)/2)) : equiv (true, t) = -(generator ^ t.val)
  isSquare_equiv_iff (z : Bool × Fin ((p-1)/2)) : IsSquare (equiv z) ↔ z.1 = false

namespace PrimeAxisCosets

theorem not_isSquare_neg_unit {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {u : (ZMod p)ˣ} (hu : IsSquare u) : ¬ IsSquare (-u) := by
  obtain ⟨v, rfl⟩ := hu.exists_sq
  rintro ⟨w, hw⟩
  have he : (w : ZMod p)^2 = -(v : ZMod p)^2 := by
    simpa only [pow_two, Units.val_neg, Units.val_mul] using congrArg Units.val hw.symm
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' v.ne_zero he hp

/-- Squaring a primitive unit gives the generator, and the sign separates its two cosets. -/
noncomputable def ofPrime (p : ℕ) [hprime : Fact p.Prime] (hp : p % 4 = 3) : PrimeAxisCosets p := by
  classical
  let m := (p-1)/2
  have hc : Fintype.card (ZMod p)ˣ = p-1 := (Nat.prime_iff_card_units p).mp hprime.out
  let a := (IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)).choose
  have ha : orderOf a = Nat.card (ZMod p)ˣ := IsCyclic.exists_ofOrder_eq_natCard.choose_spec
  rw [Nat.card_eq_fintype_card, hc] at ha
  let g := a^2
  have hg : orderOf g = m := by
    change orderOf (a^2) = (p-1)/2
    rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [ha]; exact ⟨m, by dsimp [m]; omega⟩), ha]
  have hs (i : Fin m) : IsSquare (g ^ i.val) := (IsSquare.sq a).pow i.val
  have hi : Function.Injective (fun i : Fin m => g ^ i.val) := by
    intro i j hij
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (show i.val < orderOf g by rw [hg]; exact i.isLt)
      (show j.val < orderOf g by rw [hg]; exact j.isLt) hij
  let f : Bool × Fin m → (ZMod p)ˣ
    | (false, i) => g ^ i.val
    | (true, i) => -(g ^ i.val)
  have hsign (z : Bool × Fin m) : IsSquare (f z) ↔ z.1 = false := by
    rcases z with ⟨b, i⟩
    cases b
    · exact iff_of_true (hs i) rfl
    · exact iff_of_false (not_isSquare_neg_unit hp (hs i)) (by change true ≠ false; decide)
  have hf : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have hbc : b = false ↔ c = false := (hsign (b,i)).symm.trans (h ▸ hsign (c,j))
    have : b = c := by cases b <;> cases c <;> simp_all
    subst c
    apply congrArg (Prod.mk b)
    cases b
    · exact hi h
    · exact hi (neg_inj.mp h)
  have hcard : Fintype.card (Bool × Fin m) = Fintype.card (ZMod p)ˣ := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hc, m]
    omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)
  exact ⟨g, hg, e, fun _ => rfl, fun _ => rfl, hsign⟩

/-- The sign tests whether the corresponding residue is a square in the prime field. -/
theorem isSquare_coe_equiv_iff {p : ℕ} [Fact p.Prime] (C : PrimeAxisCosets p)
    (z : Bool × Fin ((p-1)/2)) : IsSquare ((C.equiv z : (ZMod p)ˣ) : ZMod p) ↔ z.1 = false := by
  rw [← C.isSquare_equiv_iff z]
  refine ⟨?_, fun h => h.map (Units.coeHom _)⟩
  rintro ⟨a, ha⟩
  have h : a ≠ 0 := by
    intro hzero
    simp [hzero] at ha
  refine ⟨Units.mk0 a h, Units.ext ?_⟩
  exact ha

end PrimeAxisCosets

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAxisMonomials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The positive-power basis of a prime cyclotomic quotient

Multiplying the monic power basis by the unit `X` changes its exponents
from `0,…,p-2` to `1,…,p-1`, the nonzero residue classes modulo `p`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module Polynomial

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Ascending enumeration of the nonzero residue classes modulo a prime. -/
def primeAxisResidueIndex : Fin (p-1) ≃ (ZMod p)ˣ where
  toFun i := Units.mk0 (((i.val+1 : ℕ) : ZMod p)) (by
    have hi : i.val+1 < p := by have := i.isLt; omega
    exact (ZMod.val_ne_zero _).mp (by rw [ZMod.val_natCast_of_lt hi]; omega))
  invFun a := ⟨(a : ZMod p).val - 1, by
    have := (a : ZMod p).val_lt
    have := (ZMod.val_ne_zero _).mpr a.ne_zero
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (((i.val+1:ℕ) : ZMod p)).val - 1 = i.val
    rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega)]
    omega
  right_inv a := by
    apply Units.ext
    change (((a : ZMod p).val - 1 + 1 : ℕ) : ZMod p) = a
    have ha := (ZMod.val_ne_zero _).mpr a.ne_zero
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

/-- The monomials indexed by nonzero residues give a basis of the universal
prime cyclotomic quotient, over any commutative coefficient ring. -/
theorem exists_primeAxisResidueBasis :
    ∃ b : Basis (ZMod p)ˣ R (AdjoinRoot (cyclotomic p R)),
      ∀ a, b a = primeAxisCharacter R p (a : ZMod p) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := h
    let := Module.subsingleton R (AdjoinRoot (cyclotomic p R))
    exact ⟨Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _), fun a => Subsingleton.elim _ _⟩
  | inr h =>
    let := h
    let b := AdjoinRoot.powerBasis' (cyclotomic.monic p R)
    have hd : b.dim = p-1 := (natDegree_cyclotomic p R).trans (Nat.totient_prime Fact.out)
    let e := (finCongr hd).trans (primeAxisResidueIndex p)
    let X₀ := AdjoinRoot.root (cyclotomic p R)
    have hx : IsUnit X₀ :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, (Fact.out : Nat.Prime p).pos, primeAxis_pow R p⟩).isUnit
    let b' := (b.basis.map (hx.unit.mulLeftLinearEquiv R _)).reindex e
    refine ⟨b', fun a => ?_⟩
    have ha := (ZMod.val_ne_zero _).mpr a.ne_zero
    simp only [b', Basis.reindex_apply, Basis.map_apply, Units.mulLeftLinearEquiv_apply,
      hx.unit_spec, b.basis_eq_pow, primeAxisCharacter, AddChar.zmodChar_apply]
    change X₀ * X₀ ^ ((a : ZMod p).val - 1) = X₀ ^ (a : ZMod p).val
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]

/-- The action of the cyclic address group on the class of `X` supplies the
value of each basis vector as an explicit monomial. -/
def primeAxisResidueBasis : Basis (ZMod p)ˣ R (AdjoinRoot (cyclotomic p R)) :=
  Classical.choose (exists_primeAxisResidueBasis R p)

theorem primeAxisResidueBasis_apply (a : (ZMod p)ˣ) :
    primeAxisResidueBasis R p a = primeAxisCharacter R p (a : ZMod p) :=
  Classical.choose_spec (exists_primeAxisResidueBasis R p) a

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoPrimeFourierBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier eigenvectors on the signed prime-axis orbits

Reindex the nonzero monomials of the prime cyclotomic quotient by the two
cosets of squares. Fourier transformation on each coset gives a basis in
which the square generator acts diagonally and inversion exchanges the rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module Polynomial
open scoped BigOperators

variable (R : Type*) [CommRing R] {p : ℕ} [Fact p.Prime] (C : PrimeAxisCosets p)

local notation "m" => (p - 1) / 2
local notation "A" => AdjoinRoot (cyclotomic p R)

/-- The two cycles of nonzero monomials, paired by inversion of the universal root. -/
noncomputable def atTwoPrimeMonomialBasis : Basis (Bool × Fin m) R A :=
  (primeAxisResidueBasis R p).reindex C.equiv.symm

theorem atTwoPrimeMonomialBasis_apply (c : Bool) (t : Fin m) :
    atTwoPrimeMonomialBasis R C (c,t) = primeAxisCharacter R p (C.equiv (c,t)) := by
  simp [atTwoPrimeMonomialBasis, primeAxisResidueBasis_apply]

/-- The frequency `j` Fourier vector supported on the square or nonsquare orbit. -/
noncomputable def atTwoPrimeFourier (u : Rˣ) (c : Bool) (j : Fin m) : A :=
  orbitFourier (atTwoPrimeMonomialBasis R C) u c j

noncomputable def atTwoPrimeSeed (c : Bool) : A :=
  primeAxisCharacter R p (if c then -1 else 1)

theorem atTwoPrimeOrbit (c : Bool) (t : Fin m) :
    ((primeAxisAction R p C.generator).toLinearMap ^ t.val) (atTwoPrimeSeed R c) =
      atTwoPrimeMonomialBasis R C (c,t) := by
  rw [← AlgEquiv.pow_toLinearMap, primeAxisAction_pow, atTwoPrimeMonomialBasis_apply]
  change primeAxisAction R p (C.generator ^ t.val) (primeAxisCharacter R p _) = _
  cases c <;> simp [C.equiv_false, C.equiv_true]

theorem atTwoPrimeOrder :
    (primeAxisAction R p C.generator).toLinearMap ^ m = 1 := by
  rw [← AlgEquiv.pow_toLinearMap, primeAxisAction_pow, ← C.order_generator, pow_orderOf_eq_one]
  change ((primeAxisActionHom R p) 1).toLinearMap = _
  rw [map_one, AlgEquiv.one_toLinearMap]

variable (u : Rˣ)

/-- Multiplying exponents by the square generator acts diagonally on each row. -/
theorem atTwoPrimeFourier_eigen (hu : u ^ m = 1) (c : Bool) (j : Fin m) :
    primeAxisAction R p C.generator (atTwoPrimeFourier R C u c j) =
      (u : R)^j.val • atTwoPrimeFourier R C u c j :=
  orbitFourier_eigen _ _ _ hu (atTwoPrimeOrder R C) _ (atTwoPrimeOrbit R C) c j

/-- Inversion exchanges the two Fourier rows, preserving frequency. -/
theorem atTwoPrimeFourier_swap (c : Bool) (j : Fin m) :
    primeAxisAction R p (-1) (atTwoPrimeFourier R C u c j) =
      atTwoPrimeFourier R C u (!c) j := by
  apply map_orbitFourier (atTwoPrimeMonomialBasis R C) u (primeAxisAction R p (-1)).toLinearMap
  intro t
  simp only [atTwoPrimeMonomialBasis_apply, AlgEquiv.toLinearMap_apply, primeAxisAction_character]
  cases c <;> simp [C.equiv_false, C.equiv_true]

/-- The two Fourier rows together form a basis over the coefficient ring. -/
theorem exists_atTwoPrimeFourier_basis (hmpos : 0 < m) (hm : IsUnit ((m : ℕ) : R))
    (hu : u^m = 1) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ∃ b : Basis (Bool × Fin m) R A, ∀ c j, b (c,j) = atTwoPrimeFourier R C u c j :=
  exists_orbitFourier_basis _ _ _ hmpos hm hu (atTwoPrimeOrder R C) hs _ (atTwoPrimeOrbit R C)

/-- Each eigenspace is spanned by the pair of rows at that frequency. -/
theorem atTwoPrimeFourier_eigenspace (hmpos : 0 < m) (hm : IsUnit ((m : ℕ) : R))
    (hu : u^m = 1) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (j : Fin m) :
    Module.End.eigenspace (primeAxisAction R p C.generator).toLinearMap ((u:R)^j.val) =
      Submodule.span R (Set.range (fun c => atTwoPrimeFourier R C u c j)) :=
  eigenspace_eq_span_orbitFourier _ _ _ hmpos hm hu (atTwoPrimeOrder R C) hs _ (atTwoPrimeOrbit R C) j

/-- At frequency zero, the square row is the positive quadratic period. -/
theorem atTwoPrimeFourier_false_zero (hmpos : 0 < m) :
    atTwoPrimeFourier R C u false ⟨0,hmpos⟩ = quadraticPeriod (primeAxisCharacter R p) 1 := by
  classical
  simp only [atTwoPrimeFourier, orbitFourier, pow_zero, inv_one, Units.val_one, one_pow,
    one_smul, atTwoPrimeMonomialBasis_apply, quadraticPeriod_eq_sum]
  let e (t : Fin m) : ZMod p := C.equiv (false,t)
  have he : Function.Injective e := fun i j h =>
    congrArg Prod.snd (C.equiv.injective (Units.ext h))
  apply Fintype.sum_of_injective e he
  · intro x hx
    apply ite_eq_right
    intro hχ
    have hzero : x ≠ 0 := by rintro rfl; simp at hχ
    obtain ⟨⟨c,t⟩,ht⟩ := C.equiv.surjective (Units.mk0 x hzero)
    have hsign := C.isSquare_coe_equiv_iff (c,t)
    rw [ht] at hsign
    have hc : c = false := hsign.mp ((quadraticChar_one_iff_isSquare hzero).mp hχ)
    subst c
    exact hx ⟨t,congrArg Units.val ht⟩
  · intro t
    have hχ := (quadraticChar_one_iff_isSquare (C.equiv (false,t)).ne_zero).mpr
      ((C.isSquare_coe_equiv_iff (false,t)).mpr rfl)
    simp [e, hχ]

/-- At frequency zero, the nonsquare row is the negative quadratic period. -/
theorem atTwoPrimeFourier_true_zero (hp : p % 4 = 3) (hmpos : 0 < m) :
    atTwoPrimeFourier R C u true ⟨0,hmpos⟩ = quadraticPeriod (primeAxisCharacter R p) (-1) := by
  rw [← primeAxisAction_neg_period R p hp 1, ← atTwoPrimeFourier_false_zero R C u hmpos,
    atTwoPrimeFourier_swap]
  rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAxisFiber
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reduced residue fibers of a cyclotomic algebra -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- When the order is a unit, the cyclotomic algebra has reduced fibers over all
maximal ideals of the coefficient ring. -/
theorem primeAxisFiber_isReduced {O : Type*} [CommRing O] (p : ℕ)
    (hp : IsUnit (p : O)) (m : Ideal O) [m.IsMaximal] :
    IsReduced (AdjoinRoot (Polynomial.cyclotomic p O) ⧸
      m.map (AdjoinRoot.of (Polynomial.cyclotomic p O))) := by
  let := Ideal.Quotient.field m
  have hu : IsUnit (p : O ⧸ m) := by simpa using hp.map (Ideal.Quotient.mk m)
  have : NeZero (p : O ⧸ m) := ⟨hu.ne_zero⟩
  let e := AdjoinRoot.quotEquivQuotMap (Polynomial.cyclotomic p O) m
  have : IsReduced (Polynomial (O ⧸ m) ⧸ Ideal.span
      {(Polynomial.cyclotomic p O).map (Ideal.Quotient.mk m)}) := by
    rw [← Ideal.isRadical_iff_quotient_reduced, ← isRadical_iff_span_singleton,
      Polynomial.map_cyclotomic]
    exact (Polynomial.separable_cyclotomic p (O ⧸ m)).squarefree.isRadical
  exact isReduced_of_injective e e.injective

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAxisUnit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binomial generator on a positive prime axis

A linear coordinate equal to one ensures that the generator survives in every
fiber over a maximal ideal. If the fibers are reduced and a positive power of
the generator is scalar, that scalar is a unit, as is the generator itself.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An element with a unit coordinate stays nonzero in each residue fiber. -/
theorem residueFiber_ne_zero_of_unit_coordinate (b : A →ₗ[R] R) {Y : A} (hY : IsUnit (b Y))
    (P : Ideal R) (hP : P ≠ ⊤) :
    Ideal.Quotient.mk (P.map (algebraMap R A)) Y ≠ 0 := by
  intro hz
  have hmem : Y ∈ P • (⊤ : Submodule R A) := by
    rw [Ideal.smul_top_eq_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hcoord : b Y ∈ P • (⊤ : Submodule R R) :=
    Submodule.smul_top_le_comap_smul_top P b hmem
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at hcoord
  exact hP (P.eq_top_of_isUnit_mem hcoord hY)

/-- The scalar power and its generator are both units. The fiber hypothesis
is intrinsic to the algebra and does not require the base ring itself to be reduced. -/
theorem isUnit_scalar_and_generator_of_reduced_fibers
    (hred : ∀ (P : Ideal R) [P.IsMaximal], IsReduced (A ⧸ P.map (algebraMap R A)))
    (b : A →ₗ[R] R) {Y : A} (hcoord : IsUnit (b Y)) {m : ℕ} (hm : 0 < m)
    {β : R} (hY : Y ^ m = algebraMap R A β) : IsUnit β ∧ IsUnit Y := by
  have hβ : IsUnit β := by
    by_contra h
    obtain ⟨P, hP, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
    let : P.IsMaximal := hP
    let : IsReduced (A ⧸ P.map (algebraMap R A)) := hred P
    let π := Ideal.Quotient.mk (P.map (algebraMap R A))
    have hzero : π Y ^ m = 0 := by
      rw [← map_pow, hY]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hmem)
    exact residueFiber_ne_zero_of_unit_coordinate b hcoord P hP.ne_top (eq_zero_of_pow_eq_zero hzero)
  refine ⟨hβ, isUnit_of_dvd_unit (dvd_pow_self Y hm.ne') ?_⟩
  rw [hY]
  exact hβ.map (algebraMap R A)

/-- In the prime cyclotomic quotient, a coordinate equal to one is sufficient:
separability supplies the reducedness of every residue fiber. -/
theorem primeAxis_isUnit_of_power_of_coord {p : ℕ} (hp : IsUnit (p : R)) {ι : Type*}
    (b : Basis ι R (AdjoinRoot (Polynomial.cyclotomic p R)))
    {Y : AdjoinRoot (Polynomial.cyclotomic p R)} (i : ι) (hi : b.repr Y i = 1)
    {m : ℕ} {β : R} (hm : 0 < m) (hY : Y ^ m = algebraMap R _ β) :
    IsUnit β ∧ IsUnit Y :=
  isUnit_scalar_and_generator_of_reduced_fibers (fun P _ => primeAxisFiber_isReduced p hp P)
    (b.coord i) (by rw [Basis.coord_apply, hi]; exact isUnit_one) hm hY

/-- The positive-list generator is the sum of the two distinct frequency-one
basis vectors. Its coordinates survive reduction in every characteristic,
including characteristic two. -/
theorem primeAxis_sum_basis_isUnit {p : ℕ} (hp : IsUnit (p : R)) {ι : Type*}
    (b : Basis ι R (AdjoinRoot (Polynomial.cyclotomic p R))) {i j : ι} (hij : i ≠ j)
    {m : ℕ} {β : R} (hm : 0 < m) (hY : (b i + b j) ^ m = algebraMap R _ β) :
    IsUnit β ∧ IsUnit (b i + b j) := by
  classical
  exact primeAxis_isUnit_of_power_of_coord hp b i (by simp [hij]) hm hY

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoPrimePeriods
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The invariant periods on a prime axis at two

The two period sums at frequency zero add to minus one. Inversion
exchanges them. This gives a basis of the invariant eigenspace by one
and the square period, and identifies its inversion invariants with the
base ring, including in residue characteristic two.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {m : ℕ} [NeZero m]

theorem atTwoPeriod_expansion (b : Basis (Bool × Fin m) R A)
    {x : A} (hx : x ∈ Submodule.span R (Set.range fun c => b (c, 0))) :
    ∃ a d : R, x = a • b (false, 0) + d • b (true, 0) := by
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  exact ⟨f false, f true, by simpa [add_comm] using hf.symm⟩

theorem atTwoPeriod_one (b : Basis (Bool × Fin m) R A)
    (hsum : b (false, 0) + b (true, 0) = -1) : (1 : A) = -b (false, 0) - b (true, 0) := by
  linear_combination hsum

/-- A basis of the fixed eigenspace by one and the square period. -/
theorem exists_atTwoPrimePeriod_basis (b : Basis (Bool × Fin m) R A) (σ : A ≃ₐ[R] A)
    (hspan : Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1 =
      Submodule.span R (Set.range fun c => b (c, 0)))
    (hsum : b (false, 0) + b (true, 0) = -1) :
    ∃ e : Basis (Fin 2) R (Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1),
      (e 0 : A) = 1 ∧ (e 1 : A) = b (false, 0) := by
  classical
  let E := Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1
  let a : E := ⟨1, Module.End.mem_eigenspace_iff.mpr (by simp)⟩
  let u : E := ⟨b (false,0), by dsimp [E]; rw [hspan]; exact Submodule.subset_span ⟨false,rfl⟩⟩
  let v : Fin 2 → E := ![a,u]
  have hv : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hh := congrArg (fun z : E => (z : A)) hf
    change (↑(∑ j, f j • v j) : A) = 0 at hh
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] at hh
    change f 0 • (1 : A) + f 1 • b (false,0) = 0 at hh
    rw [atTwoPeriod_one b hsum, smul_sub, smul_neg] at hh
    have ht := congrArg (b.coord (true,0)) hh
    have hf₀ : f 0 = 0 := by simpa [Basis.coord_apply] using ht
    have hf' := congrArg (b.coord (false,0)) hh
    have hf₁ : f 1 = 0 := by simpa [hf₀, Basis.coord_apply] using hf'
    fin_cases i <;> assumption
  have hgen : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro x -
    obtain ⟨s,t,ht⟩ := atTwoPeriod_expansion b (x := x.val) (by rw [← hspan]; exact x.property)
    apply (Submodule.mem_span_range_iff_exists_fun R).mpr
    refine ⟨![-t,s-t], Subtype.ext ?_⟩
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower]
    change (-t) • (1 : A) + (s-t) • b (false,0) = x.val
    rw [ht, atTwoPeriod_one b hsum, smul_sub, smul_neg, neg_smul, neg_smul, sub_smul]
    abel
  exact ⟨Basis.mk hv hgen, by rw [Basis.mk_apply]; rfl, by rw [Basis.mk_apply]; rfl⟩

/-- An inversion-fixed element of the invariant eigenspace is scalar.
Inversion interchanges the coefficients of the two periods, so a fixed
element has equal coefficients. -/
theorem exists_atTwoPrimePeriod_scalar (b : Basis (Bool × Fin m) R A)
    (σ τ : A ≃ₐ[R] A)
    (hspan : Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1 =
      Submodule.span R (Set.range fun c => b (c, 0)))
    (hsum : b (false, 0) + b (true, 0) = -1)
    (hswap : ∀ c : Bool, τ (b (c,0)) = b (!c,0))
    {x : A} (hx : σ x = x) (ht : τ x = x) :
    ∃ r : R, x = algebraMap R A r := by
  have hmem : x ∈ Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1 :=
    Module.End.mem_eigenspace_iff.mpr (by simpa using hx)
  obtain ⟨a,d,he⟩ := atTwoPeriod_expansion b (hspan ▸ hmem)
  rw [he, map_add, map_smul, map_smul, hswap, hswap] at ht
  have hc := congrArg (b.coord (false, 0)) ht
  have hda : d = a := by simpa [Basis.coord_apply] using hc
  refine ⟨-a, ?_⟩
  rw [he, hda, ← smul_add, hsum, smul_neg, Algebra.smul_def, mul_one, map_neg]

/-- The sum of the frequency-one vectors has scalar m-th power. -/
theorem exists_atTwoPrimePeriod_sum_pow (b : Basis (Bool × Fin m) R A)
    (σ τ : A ≃ₐ[R] A) (u : R) (hu : u^m = 1)
    (hspan : Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1 =
      Submodule.span R (Set.range fun c => b (c, 0)))
    (hsum : b (false, 0) + b (true, 0) = -1)
    (hswap : ∀ (c : Bool) (j : Fin m), τ (b (c,j)) = b (!c,j))
    (j : Fin m) (heig : ∀ c : Bool, σ (b (c,j)) = u • b (c,j)) :
    ∃ β : R, (b (false,j) + b (true,j))^m = algebraMap R A β := by
  apply exists_atTwoPrimePeriod_scalar b σ τ hspan hsum (fun c => hswap c 0)
  · rw [map_pow, map_add, heig, heig, ← smul_add, smul_pow, hu, one_smul]
  · simp [hswap, add_comm]


section PrimeAxis

open Polynomial

variable (R : Type*) [CommRing R] {p : ℕ} [Fact p.Prime] (C : PrimeAxisCosets p)
local notation "mₚ" => (p-1)/2
local notation "Aₚ" => AdjoinRoot (cyclotomic p R)
local notation "σₚ" => primeAxisAction R p C.generator
local notation "τₚ" => primeAxisAction R p (-1)

/-- The concrete square period and frequency-one generator in the prime
cyclotomic algebra. The scalar binomial parameter and its root are both
units over the coefficient ring and the cyclotomic algebra, respectively. -/
theorem exists_atTwoPrimePeriod_data (u : Rˣ) (hp : p % 4 = 3) (hp7 : 7 ≤ p)
    (hpR : IsUnit (p : R)) (hm : IsUnit ((mₚ : ℕ) : R)) (hu : u^mₚ = 1)
    (hs : ∀ i j : Fin mₚ, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ∃ (β : Rˣ) (Y : (Aₚ)ˣ) (e : Basis (Fin 2) R (Module.End.eigenspace (σₚ).toLinearMap 1)),
      (e 0 : Aₚ) = 1 ∧ (e 1 : Aₚ) = quadraticPeriod (primeAxisCharacter R p) 1 ∧
      (Y : Aₚ) = atTwoPrimeFourier R C u false ⟨1,by omega⟩ +
        atTwoPrimeFourier R C u true ⟨1,by omega⟩ ∧
      σₚ (Y : Aₚ) = (u:R) • (Y:Aₚ) ∧ τₚ (Y:Aₚ) = (Y:Aₚ) ∧
      (Y:Aₚ)^mₚ = algebraMap R Aₚ β := by
  have hmpos : 0 < mₚ := by omega
  let : NeZero mₚ := ⟨hmpos.ne'⟩
  let j : Fin mₚ := ⟨1, by omega⟩
  obtain ⟨b, hb⟩ := exists_atTwoPrimeFourier_basis R C u hmpos hm hu hs
  have hspan : Module.End.eigenspace (σₚ).toLinearEquiv.toLinearMap 1 =
      Submodule.span R (Set.range (fun c => b (c,0))) := by
    simpa [hb] using atTwoPrimeFourier_eigenspace R C u hmpos hm hu hs (0 : Fin mₚ)
  have hu₀ : b (false,0) = quadraticPeriod (primeAxisCharacter R p) 1 := by
    rw [hb]; exact atTwoPrimeFourier_false_zero R C u hmpos
  have hd₀ : b (true,0) = quadraticPeriod (primeAxisCharacter R p) (-1) := by
    rw [hb]; exact atTwoPrimeFourier_true_zero R C u hp hmpos
  have hsum : b (false,0) + b (true,0) = -1 := by
    rw [hu₀, hd₀]
    exact quadraticPeriod_add _ (primeAxisCharacter_sum R p)
  have hswap (c : Bool) (k : Fin mₚ) : τₚ (b (c,k)) = b (!c,k) := by
    simp only [hb, atTwoPrimeFourier_swap]
  have heig (c : Bool) : σₚ (b (c,j)) = (u : R) • b (c,j) := by
    simp [hb, atTwoPrimeFourier_eigen R C u hu, j]
  obtain ⟨e, he₀, he₁⟩ := exists_atTwoPrimePeriod_basis b σₚ hspan hsum
  have hu' : (u : R)^mₚ = 1 := by simpa using congrArg Units.val hu
  obtain ⟨β, hβ⟩ := exists_atTwoPrimePeriod_sum_pow b σₚ τₚ (u : R) hu' hspan
    hsum hswap j heig
  obtain ⟨hβu, hY⟩ := primeAxis_sum_basis_isUnit hpR b
    (by simp : (false,j) ≠ (true,j)) hmpos hβ
  refine ⟨hβu.unit, hY.unit, e, he₀, he₁.trans hu₀, ?_, ?_, ?_, ?_⟩
  · rw [hY.unit_spec, hb, hb]
  · rw [hY.unit_spec, map_add, heig, heig, smul_add]
  · rw [hY.unit_spec, map_add, hswap, hswap]; exact add_comm ..
  · simpa only [hY.unit_spec, hβu.unit_spec] using hβ

end PrimeAxis

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionBinomialIso
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binomial factors at the endpoints of the integral convolution deformation

A unit scaling identifies two binomial algebras when the ratio of their
parameters is its m-th power. At the split endpoint, evaluation in the
power basis has Vandermonde matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {R : Type*} [CommRing R]

/-- The binomial algebra on a single active axis. -/
abbrev BinomialAxis (m : ℕ) (β : R) := AdjoinRoot ((X : R[X]) ^ m - C β)

theorem binomialAxis_root_pow (m : ℕ) (β : R) :
    AdjoinRoot.root ((X : R[X]) ^ m - C β) ^ m = algebraMap R (BinomialAxis m β) β := by
  apply sub_eq_zero.mp
  simpa only [eval₂_sub, eval₂_X_pow, eval₂_C, AdjoinRoot.algebraMap_eq] using
    AdjoinRoot.eval₂_root ((X : R[X]) ^ m - C β)

noncomputable def binomialScaleHom (m : ℕ) {a b : R} (w : Rˣ)
    (hw : b * (w : R) ^ m = a) : BinomialAxis m a →ₐ[R] BinomialAxis m b :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ..)
    (algebraMap R _ (w : R) * AdjoinRoot.root _) (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, Algebra.ofId_apply, AlgHom.coe_toRingHom,
        mul_pow, binomialAxis_root_pow, ← map_pow, ← map_mul, mul_comm ((w : R)^m), hw, sub_self])

theorem binomialScaleHom_root (m : ℕ) {a b : R} (w : Rˣ)
    (hw : b * (w : R)^m = a) :
    binomialScaleHom m w hw (AdjoinRoot.root _) =
      algebraMap R _ (w : R) * AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root ..

/-- The generator at the source is sent to the scaled generator at the target. -/
noncomputable def binomialScaleEquiv (m : ℕ) {a b : R} (w : Rˣ)
    (hw : b * (w : R)^m = a) : BinomialAxis m a ≃ₐ[R] BinomialAxis m b := by
  have hi : a * (↑w⁻¹ : R)^m = b := by
    rw [← hw, mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
  refine .ofAlgHom (binomialScaleHom m w hw) (binomialScaleHom m w⁻¹ hi)
    (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_) <;>
    rw [AlgHom.comp_apply, binomialScaleHom_root, map_mul, AlgHom.commutes,
      binomialScaleHom_root, ← mul_assoc, ← map_mul, ← Units.val_mul] <;> simp

@[simp] theorem binomialScaleEquiv_root (m : ℕ) {a b : R} (w : Rˣ)
    (hw : b * (w : R)^m = a) :
    binomialScaleEquiv m w hw (AdjoinRoot.root _) =
      algebraMap R _ (w : R) * AdjoinRoot.root _ :=
  binomialScaleHom_root m w hw

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformationSplit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Split-grid evaluation for the integral deformation

The two quadratic nodes and the scaled roots of the binomial provide one square Vandermonde
matrix each. Their tensor grid diagonalizes the long-jet product. Its inverse and the
linear readback at one recover all short-jet output coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix
open scoped Kronecker BigOperators

variable {R A σ : Type*} [CommRing R] [CommRing A] [Fintype σ] [DecidableEq σ]

/-- Coordinates of a basis monomial or evaluation point on the active axes. -/
abbrev Address (m : σ → ℕ) := ∀ i, Fin 2 × Fin (m i)

/-- Tensor of the two Vandermonde transforms on each active axis. -/
noncomputable def evaluationGrid (m : σ → ℕ) (u : σ → Fin 2 → A)
    (y : ∀ i, Fin (m i) → A) : Matrix (Address m) (Address m) A :=
  gridTensor fun i => vandermonde (u i) ⊗ₖ vandermonde (y i)

/-- The inverse tensor uses the inverse transforms on the two coordinates of every axis. -/
noncomputable def interpolationGrid (m : σ → ℕ) (u : σ → Fin 2 → A)
    (y : ∀ i, Fin (m i) → A) : Matrix (Address m) (Address m) A :=
  gridTensor fun i => (vandermonde (u i))⁻¹ ⊗ₖ (vandermonde (y i))⁻¹

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionQuadraticIso
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The quadratic algebra on each deformation axis

The defining quotient has coordinates in the basis `1, U`. Evaluation at two roots
whose difference is invertible identifies it with a product. At the other endpoint,
a new generator congruent to the old one modulo the nilpotent parameter gives an
invertible basis change.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The quadratic relation on an axis after specializing its constant coefficient. -/
noncomputable def quadraticAxisPoly (c : R) : R[X] := X ^ 2 + X + C c

/-- The algebra obtained by adjoining a generator with `U² + U + c = 0`. -/
abbrev QuadraticAxis (c : R) := AdjoinRoot (quadraticAxisPoly c)

theorem quadraticAxis_root_relation (c : R) :
    AdjoinRoot.root (quadraticAxisPoly c) ^ 2 + AdjoinRoot.root (quadraticAxisPoly c) +
      algebraMap R (QuadraticAxis c) c = 0 := by
  have h := AdjoinRoot.mk_self (f := quadraticAxisPoly c)
  change AdjoinRoot.mk (quadraticAxisPoly c) (X^2 + X + C c) = 0 at h
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact h

abbrev Coordinates (c : R) := QuadraticAlgebra R (-c) (-1)

theorem coordinates_root_relation (c : R) :
    (ω : Coordinates c) ^ 2 + ω + algebraMap R _ c = 0 := by
  ext <;> simp [sq]

noncomputable def coordinateLift {A : Type*} [CommRing A] [Algebra R A]
    (c : R) (v : A) (hv : v ^ 2 + v + algebraMap R A c = 0) :
    Coordinates c →ₐ[R] A :=
  QuadraticAlgebra.lift ⟨v, by
    simp only [Algebra.smul_def, map_neg, map_one, mul_one, neg_one_mul]
    linear_combination hv⟩

@[simp] theorem coordinateLift_omega {A : Type*} [CommRing A] [Algebra R A]
    (c : R) (v : A) (hv) : coordinateLift c v hv ω = v := by
  simp [coordinateLift]

/-- Identify the monic quotient with its two coordinates. -/
noncomputable def quadraticAxisEquiv (c : R) :
    QuadraticAxis c ≃ₐ[R] QuadraticAlgebra R (-c) (-1) := by
  let f := AdjoinRoot.liftAlgHom (quadraticAxisPoly c) (Algebra.ofId R (Coordinates c))
    (ω : Coordinates c) (by simpa [quadraticAxisPoly] using coordinates_root_relation c)
  let g := coordinateLift c (AdjoinRoot.root (quadraticAxisPoly c)) (quadraticAxis_root_relation c)
  exact AlgEquiv.ofAlgHom f g (QuadraticAlgebra.algHom_ext (by simp [f, g]))
    (AdjoinRoot.algHom_ext (by simp [f, g]))

@[simp] theorem quadraticAxisEquiv_root (c : R) :
    quadraticAxisEquiv c (AdjoinRoot.root (quadraticAxisPoly c)) = ω := by
  exact AdjoinRoot.liftAlgHom_root (quadraticAxisPoly c) (Algebra.ofId R (Coordinates c)) ω
    (by simpa [quadraticAxisPoly] using coordinates_root_relation c)

/-- Backport: an `R`-algebra map between quadratic algebras is bijective exactly when the
`ω`-coordinate of the image of `ω` is a unit. -/
theorem _root_.QuadraticAlgebra.isUnit_im_omega_iff_bijective {S : Type*} [CommRing S]
    {a b a' b' : S} (f : QuadraticAlgebra S a b →ₐ[S] QuadraticAlgebra S a' b') :
    IsUnit (f ω).im ↔ Function.Bijective f := by
  have hf : ∀ q : QuadraticAlgebra S a b,
      f q = ⟨q.re + q.im * (f ω).re, q.im * (f ω).im⟩ := by
    intro q
    have hq : q = algebraMap S _ q.re + q.im • (ω : QuadraticAlgebra S a b) := by
      ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, AlgHom.commutes, map_smul]
    ext <;> simp
  constructor
  · intro hu
    constructor
    · intro x y hxy
      rw [hf x, hf y] at hxy
      have him : x.im = y.im := hu.mul_left_inj.mp (congrArg QuadraticAlgebra.im hxy)
      have hre := congrArg QuadraticAlgebra.re hxy
      dsimp only at hre
      rw [him, add_left_inj] at hre
      exact QuadraticAlgebra.ext hre him
    · intro z
      refine ⟨⟨z.re - z.im * ↑hu.unit⁻¹ * (f ω).re, z.im * ↑hu.unit⁻¹⟩, ?_⟩
      rw [hf]
      ext
      · dsimp only
        ring
      · dsimp only
        rw [mul_assoc, hu.val_inv_mul, mul_one]
  · rintro ⟨-, hs⟩
    obtain ⟨q, hq⟩ := hs ω
    have h1 := congrArg QuadraticAlgebra.im hq
    rw [hf] at h1
    simp only [QuadraticAlgebra.omega_im] at h1
    exact IsUnit.of_mul_eq_one_right _ h1

/-- Sending the generator to a root congruent to the original generator modulo a
nilpotent scalar induces an isomorphism. Its determinant in the two power bases
is the coefficient of the original generator, congruent to one. -/
noncomputable def quadraticAxisChange {c d z : R} (hz : IsNilpotent z) (v : QuadraticAxis c)
    (hv : v ^ 2 + v + algebraMap R _ d = 0)
    (hcong : algebraMap R _ z ∣ v - AdjoinRoot.root (quadraticAxisPoly c)) :
    QuadraticAxis d ≃ₐ[R] QuadraticAxis c := by
  let e := quadraticAxisEquiv c
  have hroot : (e v)^2 + e v + algebraMap R _ d = 0 := by
    simpa only [map_add, map_pow, AlgEquiv.commutes, map_zero] using congrArg e hv
  let f := coordinateLift d (e v) hroot
  have hunit : IsUnit (e v).im := by
    obtain ⟨w, hw⟩ := hcong
    have hi : (e v).im - 1 = z * (e w).im := by
      have heq : e v - (ω : Coordinates c) = algebraMap R _ z * e w := by
        simpa only [map_sub, map_mul, e.commutes, e, quadraticAxisEquiv_root] using congrArg e hw
      simpa using congrArg QuadraticAlgebra.im heq
    have hn := (Commute.all z (e w).im).isNilpotent_mul_right hz
    rw [← hi] at hn
    simpa using hn.isUnit_add_one
  exact (quadraticAxisEquiv d).trans
    ((AlgEquiv.ofBijective f ((QuadraticAlgebra.isUnit_im_omega_iff_bijective f).mp
      (by simpa [f] using hunit))).trans e.symm)

@[simp] theorem quadraticAxisChange_root {c d z : R} (hz : IsNilpotent z)
    (v : QuadraticAxis c) (hv hcong) :
    quadraticAxisChange (d := d) hz v hv hcong (AdjoinRoot.root (quadraticAxisPoly d)) = v := by
  simp [quadraticAxisChange]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformationBlock
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tensor product of the integral summand's axis algebras

The monomials in the quadratic and binomial generators give a basis for the summand. In
this basis, every multiplication is given by the products of the axis structure constants.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module
open scoped BigOperators

variable {R A σ : Type*} [CommRing R] [CommRing A]

/-- An active block after specialization, with one quadratic and one binomial algebra per axis. -/
abbrev Block (m : σ → ℕ) (c b : σ → A) :=
  ⨂[A] i, QuadraticAxis (c i) ⊗[A] BinomialAxis (m i) (b i)

/-- Power coordinates for the quadratic monic quotient. -/
noncomputable def quadraticBasis (c : A) : Basis (Fin 2) A (QuadraticAxis c) :=
  (QuadraticAlgebra.basis (-c) (-1)).map (quadraticAxisEquiv c).symm.toLinearEquiv

theorem quadraticBasis_apply (c : A) (j : Fin 2) :
    quadraticBasis c j = AdjoinRoot.root (quadraticAxisPoly c) ^ j.val := by
  apply (quadraticAxisEquiv c).injective
  simp only [quadraticBasis, Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply, map_pow, quadraticAxisEquiv_root]
  fin_cases j
  · ext <;> simp [QuadraticAlgebra.basis, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · ext <;> simp [QuadraticAlgebra.basis]

/-- Power coordinates for the binomial monic quotient. -/
noncomputable def binomialBasis [Nontrivial A] {m : ℕ} (hm : 0 < m) (b : A) :
    Basis (Fin m) A (BinomialAxis m b) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C b hm.ne')).basis.reindex
    (finCongr (show ((X : A[X])^m - C b).natDegree = m from natDegree_X_pow_sub_C))

theorem binomialBasis_apply [Nontrivial A] {m : ℕ} (hm : 0 < m) (b : A) (j : Fin m) :
    binomialBasis hm b j = AdjoinRoot.root ((X : A[X])^m - C b) ^ j.val := by
  simp [binomialBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

variable [Fintype σ] [DecidableEq σ]

/-- The tensor of the quadratic and binomial power bases on all active axes. -/
noncomputable def blockBasis [Nontrivial A] (m : σ → ℕ) (hm : ∀ i, 0 < m i) (c b : σ → A) :
    Basis (Address m) A (Block m c b) :=
  Basis.piTensorProduct (fun i => (quadraticBasis (c i)).tensorProduct (binomialBasis (hm i) (b i)))

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimePresentation
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Presentation of the nonscalar factor on a prime axis

The quadratic and binomial relations induce an algebra map from the tensor
of the two monic quotients. When the vectors `Y^j, U*Y^j` form a basis,
this map identifies the two algebras in their indicated power coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {m : ℕ} {ρ β : R} {U Y : A}

/-- Evaluate the two defining generators in a commutative algebra. -/
noncomputable def primeAxisPresentationHom
    (hU : U^2 + U + algebraMap R A ρ = 0) (hY : Y^m = algebraMap R A β) :
    (QuadraticAxis ρ ⊗[R] BinomialAxis m β) →ₐ[R] A :=
  Algebra.TensorProduct.lift
    (AdjoinRoot.liftAlgHom (quadraticAxisPoly ρ) (Algebra.ofId R A) U
      (by simpa [quadraticAxisPoly] using hU))
    (AdjoinRoot.liftAlgHom ((X : R[X])^m - C β) (Algebra.ofId R A) Y
      (by simpa using sub_eq_zero.mpr hY))
    (fun _ _ => Commute.all ..)

/-- Evaluation carries the tensor of power basis vectors to its monomial. -/
@[simp] theorem primeAxisPresentationHom_basis [Nontrivial R] (hm : 0 < m)
    (hU : U^2 + U + algebraMap R A ρ = 0) (hY : Y^m = algebraMap R A β)
    (ij : Fin 2 × Fin m) :
    primeAxisPresentationHom hU hY
      (((quadraticBasis ρ).tensorProduct (binomialBasis hm β)) ij) =
      U^ij.1.val * Y^ij.2.val := by
  simp only [primeAxisPresentationHom, Basis.tensorProduct_apply', Algebra.TensorProduct.lift_tmul,
    quadraticBasis_apply, binomialBasis_apply, map_pow, AdjoinRoot.liftAlgHom_root]

/-- The indicated target basis gives the presentation as the tensor of the two axis algebras. -/
noncomputable def primeAxisPresentationEquiv [Nontrivial R] (hm : 0 < m)
    (hU : U^2 + U + algebraMap R A ρ = 0) (hY : Y^m = algebraMap R A β)
    (e : Basis (Fin 2 × Fin m) R A)
    (e₀ : ∀ j, e (0,j) = Y^j.val) (e₁ : ∀ j, e (1,j) = U * Y^j.val) :
    (QuadraticAxis ρ ⊗[R] BinomialAxis m β) ≃ₐ[R] A := by
  let b := (quadraticBasis ρ).tensorProduct (binomialBasis hm β)
  let f := primeAxisPresentationHom hU hY
  let l := b.equiv e (Equiv.refl _)
  have hf : f.toLinearMap = l.toLinearMap := by
    apply b.ext
    rintro ⟨i,j⟩
    change primeAxisPresentationHom hU hY (b (i,j)) = l (b (i,j))
    rw [Basis.equiv_apply, primeAxisPresentationHom_basis]
    fin_cases i <;> simp [e₀, e₁]
  exact AlgEquiv.ofBijective f (show Function.Bijective f.toLinearMap by rw [hf]; exact l.bijective)

/-- In the presentation equivalence the source basis is sent to the chosen target basis. -/
@[simp] theorem primeAxisPresentationEquiv_basis [Nontrivial R] (hm : 0 < m)
    (hU : U^2 + U + algebraMap R A ρ = 0) (hY : Y^m = algebraMap R A β)
    (e : Basis (Fin 2 × Fin m) R A)
    (e₀ : ∀ j, e (0,j) = Y^j.val) (e₁ : ∀ j, e (1,j) = U * Y^j.val)
    (ij : Fin 2 × Fin m) :
    primeAxisPresentationEquiv hm hU hY e e₀ e₁
      (((quadraticBasis ρ).tensorProduct (binomialBasis hm β)) ij) = e ij := by
  change primeAxisPresentationHom hU hY _ = _
  rw [primeAxisPresentationHom_basis]
  rcases ij with ⟨i,j⟩
  fin_cases i <;> simp [e₀, e₁]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionPrimeQuadratic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quadratic deformation on the prime axes at two

For a prime of residue three modulo four the quadratic period parameter is the integer
`(p + 1) / 4` and the discriminant is `-p`. This makes the endpoint constructions
available in every finite jet over the two-local coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {p : ℕ}

/-- The prime-axis length and its half-length are both odd at residue three modulo four. -/
theorem primeAxis_odd_parameters (hp : p % 4 = 3) : Odd p ∧ Odd ((p-1)/2) := by
  constructor
  · exact ⟨p/2, by omega⟩
  · exact ⟨p/4, by omega⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAxisEigenspace
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shifting the prime-axis eigenspaces

In the two-orbit prime-axis construction, the unit `Y` has eigenvalue `u`.
Multiplication by its powers transports the invariant basis `1,U` to the
basis `Y^j,U*Y^j` in frequency `j`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Multiplication by `Y^j` identifies the fixed submodule with the
`u^j`-eigenspace of the prime-axis automorphism. -/
def primeAxisEigenspaceEquiv (σ : A ≃ₐ[R] A) (u : Rˣ) (Y : Aˣ)
    (hY : σ (Y : A) = (u : R) • (Y : A)) (j : ℕ) :
    Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1 ≃ₗ[R]
      Module.End.eigenspace σ.toLinearEquiv.toLinearMap ((u : R)^j) := by
  have hpow : σ ((Y : A)^j) = (u : R)^j • (Y : A)^j := by
    rw [map_pow, hY, smul_pow]
  have hinv : σ (((Y⁻¹ : Aˣ) : A)^j) = ((↑(u⁻¹) : R)^j) • (↑(Y⁻¹) : A)^j := by
    let V := Units.map σ.toAlgHom.toMonoidHom Y
    let W := Units.map (algebraMap R A).toMonoidHom u * Y
    have hVW : V = W := Units.ext (by simpa [V, W, Algebra.smul_def] using hY)
    have hwi := congrArg (fun v : Aˣ => (↑(v⁻¹) : A)) hVW
    change σ (↑(Y⁻¹) : A) = _ at hwi
    rw [map_pow, hwi]
    simp [W, Algebra.smul_def, mul_pow, mul_comm]
  exact
    { toFun := fun x => ⟨x.val * (Y : A)^j, by
        have hx := Module.End.mem_eigenspace_iff.mp x.property
        change σ x.val = (1 : R) • x.val at hx
        rw [one_smul] at hx
        apply Module.End.mem_eigenspace_iff.mpr
        change σ (_ * _) = _
        rw [map_mul, hx, hpow, mul_smul_comm]⟩
      invFun := fun x => ⟨x.val * (↑(Y⁻¹) : A)^j, by
        have hx := Module.End.mem_eigenspace_iff.mp x.property
        change σ x.val = (u : R)^j • x.val at hx
        apply Module.End.mem_eigenspace_iff.mpr
        change σ (_ * _) = _
        rw [map_mul, hx, hinv, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow,
          Units.mul_inv, one_pow]⟩
      left_inv := fun x => Subtype.ext (by
        change _ * _ * _ = _
        rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one])
      right_inv := fun x => Subtype.ext (by
        change _ * _ * _ = _
        rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one])
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun r x => Subtype.ext (smul_mul_assoc _ _ _) }

@[simp] theorem primeAxisEigenspaceEquiv_apply (σ : A ≃ₐ[R] A) (u : Rˣ) (Y : Aˣ)
    (hY : σ (Y : A) = (u : R) • (Y : A)) (j : ℕ)
    (x : Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1) :
    ((primeAxisEigenspaceEquiv σ u Y hY j x : _) : A) = (x : A) * (Y : A)^j := rfl

@[simp] theorem primeAxisEigenspaceEquiv_symm_apply (σ : A ≃ₐ[R] A) (u : Rˣ) (Y : Aˣ)
    (hY : σ (Y : A) = (u : R) • (Y : A)) (j : ℕ)
    (x : Module.End.eigenspace σ.toLinearEquiv.toLinearMap ((u : R)^j)) :
    (((primeAxisEigenspaceEquiv σ u Y hY j).symm x : _) : A) =
      (x : A) * (↑(Y⁻¹) : A)^j := rfl

/-- The pair `Y^j,U*Y^j` forms a basis of the `u^j`-eigenspace whenever
`1,U` is a basis of the fixed submodule. -/
theorem exists_primeAxisEigenspace_basis (σ : A ≃ₐ[R] A) (u : Rˣ) (Y : Aˣ)
    (hY : σ (Y : A) = (u : R) • (Y : A)) (U : A)
    (b : Basis (Fin 2) R (Module.End.eigenspace σ.toLinearEquiv.toLinearMap 1))
    (h₀ : (b 0 : A) = 1) (h₁ : (b 1 : A) = U) (j : ℕ) :
    ∃ e : Basis (Fin 2) R (Module.End.eigenspace σ.toLinearEquiv.toLinearMap ((u : R)^j)),
      (e 0 : A) = (Y : A)^j ∧ (e 1 : A) = U * (Y : A)^j := by
  refine ⟨b.map (primeAxisEigenspaceEquiv σ u Y hY j), ?_, ?_⟩ <;>
    simp [h₀, h₁]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeFactor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The nonscalar prime-axis factor over the odd-denominator coefficients

In the two-orbit Fourier basis, the fixed algebra has basis `1,U`.
Multiplication by a unit of frequency one shifts that basis to each
frequency. The resulting monomials identify the nonscalar factor with
the tensor of its quadratic and binomial presentations.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module TensorProduct

variable (R : Type*) [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
  (C : PrimeAxisCosets p) (u : Rˣ)

local notation "mₚ" => (p - 1) / 2
local notation "Aₚ" => AdjoinRoot (cyclotomic p R)
local notation "ρₚ" => (((p + 1) / 4 : ℕ) : R)
local notation "Uₚ" => quadraticPeriod (primeAxisCharacter R p) 1
local notation "σₚ" => primeAxisAction R p C.generator

/-- The unit binomial constant, its frequency-one root, and the prime-axis
presentation in the specified power coordinates. -/
structure AtTwoPrimeFactor (hp7 : 7 ≤ p) where
  beta : Rˣ
  generator : Aₚˣ
  generator_eq : (generator : Aₚ) = atTwoPrimeFourier R C u false ⟨1, by omega⟩ +
    atTwoPrimeFourier R C u true ⟨1, by omega⟩
  equiv : (QuadraticAxis ρₚ ⊗[R] BinomialAxis mₚ (beta : R)) ≃ₐ[R] Aₚ
  equiv_basis (i : Fin 2 × Fin mₚ) :
    equiv (((quadraticBasis ρₚ).tensorProduct (binomialBasis (by omega : 0 < mₚ) (beta : R))) i) =
      Uₚ ^ i.1.val * (generator : Aₚ) ^ i.2.val
  eigen_basis (i : Fin 2 × Fin mₚ) :
    σₚ (Uₚ ^ i.1.val * (generator : Aₚ) ^ i.2.val) =
      (u:R)^i.2.val • (Uₚ ^ i.1.val * (generator : Aₚ) ^ i.2.val)

/-- The two-orbit presentation for any base with an invertible prime and
a separated system of roots of unity of the half-length. -/
noncomputable def atTwoPrimeFactor (hp : p % 4 = 3) (hp7 : 7 ≤ p)
    (hpR : IsUnit (p : R)) (hm : IsUnit ((mₚ : ℕ) : R)) (hu : u^mₚ = 1)
    (hs : ∀ i j : Fin mₚ, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    AtTwoPrimeFactor R C u hp7 := by
  classical
  apply Classical.choice
  obtain ⟨β, Y, e₀, h₀, h₁, hY, heY, _, hpow⟩ :=
    exists_atTwoPrimePeriod_data R C u hp hp7 hpR hm hu hs
  let σ := σₚ
  have hmpos : 0 < mₚ := by omega
  obtain ⟨b, hb⟩ := exists_atTwoPrimeFourier_basis R C u hmpos hm hu hs
  have hbσ (c : Bool) (j : Fin mₚ) : σ.toLinearMap (b (c,j)) = (u:R)^j.val • b (c,j) := by
    rw [hb]; exact atTwoPrimeFourier_eigen R C u hu c j
  choose v hv₀ hv₁ using fun j : Fin mₚ =>
    exists_primeAxisEigenspace_basis σ u Y heY Uₚ e₀ h₀ h₁ j.val
  obtain ⟨e, he⟩ := exists_cyclicEigen_basis σ.toLinearMap u hu hm hs b hbσ v
  have e₀' (j : Fin mₚ) := (he 0 j).trans (hv₀ j)
  have e₁' (j : Fin mₚ) := (he 1 j).trans (hv₁ j)
  have hU : Uₚ ^ 2 + Uₚ + algebraMap R Aₚ ρₚ = 0 := by
    simpa only [map_natCast] using primeAxis_square_period R p hp
  let f := primeAxisPresentationEquiv hmpos hU hpow e e₀' e₁'
  have hmon (i : Fin 2 × Fin mₚ) : e i = Uₚ^i.1.val * (Y:Aₚ)^i.2.val := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> simp [e₀', e₁']
  refine ⟨⟨β, Y, hY, f, fun i => (primeAxisPresentationEquiv_basis ..).trans (hmon i), ?_⟩⟩
  rintro ⟨i,j⟩
  rw [← hmon (i,j), he]
  exact Module.End.mem_eigenspace_iff.mp (v j i).property

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeCoefficients
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients of the prime-axis presentation at two

The prime-axis factorization is formed over the cyclotomic order before
extending scalars to either jet. Every divisor of its odd conductor
supplies separated Fourier nodes in the order itself.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {M m : ℕ}

theorem adjoinRoot_nontrivial_of_monic_Q556_p1 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

theorem cyclotomicCoefficients_nontrivial_aux (R : Type*) [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 0 < k) : Nontrivial (CyclotomicCoefficients R k) := by
  apply adjoinRoot_nontrivial_of_monic_Q556_p1 (cyclotomic.monic k R)
  rw [degree_eq_natDegree (cyclotomic.monic k R).ne_zero, natDegree_cyclotomic]
  exact_mod_cast Nat.totient_pos.mpr hk

/-- The odd cyclotomic coefficient algebra is nontrivial. -/
theorem atTwoCoefficients_nontrivial (hM : 0 < M) :
    Nontrivial (CyclotomicCoefficients TwoLocalQuadratic M) := by
  let : Nontrivial TwoLocalQuadratic :=
    cyclotomicCoefficients_nontrivial_aux TwoLocalBase (by decide : 0 < 3)
  exact cyclotomicCoefficients_nontrivial_aux TwoLocalQuadratic hM

/-- Odd integer scalars are invertible in the cyclotomic order at two. -/
theorem atTwoCoefficients_isUnit_odd (M : ℕ) {k : ℕ} (hk : Odd k) :
    IsUnit (k : CyclotomicCoefficients TwoLocalQuadratic M) := by
  have h : IsUnit (k : TwoLocalBase) := isUnit_natCast_protectedRationals hk.pos.ne' (by
    simpa using Nat.coprime_two_left.mpr hk)
  let f := (algebraMap TwoLocalQuadratic (CyclotomicCoefficients TwoLocalQuadratic M)).comp
    (algebraMap TwoLocalBase TwoLocalQuadratic)
  simpa using h.map f

/-- Before passage to the jets, every divisor of the conductor supplies
a unit root whose distinct Fourier powers differ by units. -/
theorem atTwoCoefficients_axisRoot (hM : Odd M) (hm : m ∣ M) :
    ∃ u : (CyclotomicCoefficients TwoLocalQuadratic M)ˣ,
      (u : CyclotomicCoefficients TwoLocalQuadratic M) =
        AdjoinRoot.root (cyclotomic M TwoLocalQuadratic)^(M/m) ∧
      u^m = 1 ∧ ∀ i j : Fin m, i ≠ j →
        IsUnit ((u : CyclotomicCoefficients TwoLocalQuadratic M)^i.val -
          (u : CyclotomicCoefficients TwoLocalQuadratic M)^j.val) := by
  have hξ := cyclotomicCoordinate_isRoot TwoLocalQuadratic M (RingHom.id _)
  obtain ⟨hpow, hsep⟩ := cyclotomicNodePowers hξ hM.pos (atTwoCoefficients_isUnit_odd M hM) hm
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one hpow (Nat.pos_of_dvd_of_pos hm hM.pos).ne'
  exact ⟨u, hu, Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hpow),
    by simpa only [hu] using hsep⟩


/-- The nonscalar factorization on a selected prime axis, over the cyclotomic
order before either deformation endpoint. -/
theorem atTwoCoefficients_primeFactor {p : ℕ} [Fact p.Prime] (hM : Odd M)
    (hp : p % 4 = 3) (hp7 : 7 ≤ p) (hd : (p-1)/2 ∣ M) :
    let O := CyclotomicCoefficients TwoLocalQuadratic M
    letI : Nontrivial O := atTwoCoefficients_nontrivial hM.pos
    ∃ u : Oˣ, (u : O) = AdjoinRoot.root (cyclotomic M TwoLocalQuadratic)^(M/((p-1)/2)) ∧
      u^((p-1)/2) = 1 ∧
      (∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:O)^i.val - (u:O)^j.val)) ∧
      Nonempty (AtTwoPrimeFactor O (PrimeAxisCosets.ofPrime p hp) u hp7) := by
  let : Nontrivial (CyclotomicCoefficients TwoLocalQuadratic M) := atTwoCoefficients_nontrivial hM.pos
  obtain ⟨u,hu₀,hu,hs⟩ := atTwoCoefficients_axisRoot hM hd
  obtain ⟨hpo,hmo⟩ := primeAxis_odd_parameters hp
  exact ⟨u, hu₀, hu, hs, ⟨atTwoPrimeFactor _ _ u hp hp7 (atTwoCoefficients_isUnit_odd M hpo)
    (atTwoCoefficients_isUnit_odd M hmo) hu hs⟩⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeCRT
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting the scalar factor on a prime cyclic axis

Evaluation at one and reduction modulo the prime cyclotomic polynomial split the cyclic algebra
when the prime is a unit. In the two nonzero orbits, only the two constant frequencies interact
with the coefficient at the zero address.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module
open scoped BigOperators

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]

theorem cyclotomic_eval_one_prime : (cyclotomic p R).eval 1 = p := by
  simp [cyclotomic_prime R p]

theorem cyclotomic_mul_linear :
    cyclotomic p R * (X - C (1 : R)) = X ^ p - C 1 := by
  rw [cyclotomic_prime R p, C_1, geom_sum_mul]

noncomputable def primeCyclicCRTHom :
    BinomialAxis p (1 : R) →ₐ[R] R × AdjoinRoot (cyclotomic p R) :=
  (AdjoinRoot.liftAlgHom _ (AlgHom.id R R) 1 (by simp)).prod
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId ..) (AdjoinRoot.root (cyclotomic p R))
      (by simp [primeAxis_pow]))

theorem primeCyclicCRTHom_mk (q : R[X]) :
    primeCyclicCRTHom R p (AdjoinRoot.mk _ q) = (q.eval 1, AdjoinRoot.mk _ q) := by
  apply Prod.ext
  · rfl
  · exact AdjoinRoot.aeval_eq q

/-- The Chinese remainder isomorphism, in the order scalar then cyclotomic factor. -/
noncomputable def primeCyclicCRT (hp : IsUnit (p : R)) :
    BinomialAxis p (1 : R) ≃ₐ[R] R × AdjoinRoot (cyclotomic p R) := by
  apply AlgEquiv.ofBijective (primeCyclicCRTHom R p)
  constructor
  · intro a b hab
    obtain ⟨s, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [primeCyclicCRTHom_mk, primeCyclicCRTHom_mk, Prod.mk.injEq] at hab
    obtain ⟨hAtOne, hAtRoot⟩ := hab
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp hAtRoot
    have hprod := congrArg (Polynomial.eval 1) hq
    rw [eval_sub, hAtOne, sub_self, eval_mul, cyclotomic_eval_one_prime] at hprod
    obtain ⟨g, hg⟩ := (dvd_iff_isRoot (p := q) (a := (1:R))).mpr
      ((hp.mul_right_eq_zero).mp hprod.symm)
    exact AdjoinRoot.mk_eq_mk.mpr ⟨g, by rw [hq, hg, ← mul_assoc, cyclotomic_mul_linear]⟩
  · rintro ⟨a, b⟩
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
    let k : R := (↑(hp.unit⁻¹) : R) * (a - f.eval 1)
    have hk : (p : R) * k = a - f.eval 1 := by
      dsimp [k]
      rw [← mul_assoc, hp.mul_val_inv, one_mul]
    refine ⟨AdjoinRoot.mk _ (f + cyclotomic p R * C k), ?_⟩
    rw [primeCyclicCRTHom_mk]
    simp only [eval_add, eval_mul, cyclotomic_eval_one_prime, eval_C, hk, add_sub_cancel,
      map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

theorem primeCyclicCRT_mk (hp : IsUnit (p : R)) (q : R[X]) :
    primeCyclicCRT R p hp (AdjoinRoot.mk _ q) = (q.eval 1, AdjoinRoot.mk _ q) :=
  primeCyclicCRTHom_mk R p q

theorem primeCyclicCRT_root (hp : IsUnit (p : R)) :
    primeCyclicCRT R p hp (AdjoinRoot.root _) = (1, AdjoinRoot.root (cyclotomic p R)) := by
  simpa only [eval_X, AdjoinRoot.mk_X] using primeCyclicCRT_mk R p hp X

/-- The power basis of the cyclic algebra, indexed by its additive address group. -/
noncomputable def primeCyclicBasis [Nontrivial R] : Basis (ZMod p) R (BinomialAxis p (1 : R)) :=
  (binomialBasis (Fact.out : p.Prime).pos (1 : R)).reindex (ZMod.finEquiv p).toEquiv

theorem primeCyclicBasis_apply [Nontrivial R] (a : ZMod p) :
    primeCyclicBasis R p a = AdjoinRoot.root _ ^ a.val := by
  rw [primeCyclicBasis, Basis.reindex_apply, binomialBasis_apply]
  cases p with
  | zero => cases (Fact.out : Nat.Prime 0).ne_zero rfl
  | succ p => rfl

theorem primeCyclicCRT_basis [Nontrivial R] (hp : IsUnit (p : R)) (a : ZMod p) :
    primeCyclicCRT R p hp (primeCyclicBasis R p a) = (1, primeAxisCharacter R p a) := by
  rw [primeCyclicBasis_apply, map_pow, primeCyclicCRT_root]
  exact Prod.ext (one_pow _) rfl

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeMatrix
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclic columns of the prime-axis transform

The scalar coordinate and the quadratic-binomial monomials label the output
rows. Products of columns have the same structure constants as the original
endpoint of the deformation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R] [Nontrivial R] {m p : ℕ} {ρ β : R}

/-- Output coordinates of an axis, with the scalar at `none`. -/
abbrev PrimeAxisRow (m : ℕ) := Option (Fin 2 × Fin m)

/-- Power basis of the active factor of a prime axis. -/
noncomputable abbrev primeAxisActiveBasis (hm : 0 < m) (ρ β : R) :=
  (quadraticBasis ρ).tensorProduct (binomialBasis hm β)

/-- The scalar and active monomials together give the full output basis. -/
noncomputable def primeAxisOutputBasis (hm : 0 < m) (ρ β : R) :
    Basis (PrimeAxisRow m) R (R × (QuadraticAxis ρ ⊗[R] BinomialAxis m β)) :=
  ((Basis.singleton PUnit.{1} R).prod (primeAxisActiveBasis hm ρ β)).reindex
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm)

@[simp] theorem primeAxisOutputBasis_repr_none (hm : 0 < m) (x) :
    (primeAxisOutputBasis hm ρ β).repr x none = x.1 := by
  simp [primeAxisOutputBasis, Basis.repr_reindex_apply, -Basis.repr_reindex]

@[simp] theorem primeAxisOutputBasis_repr_some (hm : 0 < m) (x) (k) :
    (primeAxisOutputBasis hm ρ β).repr x (some k) = (primeAxisActiveBasis hm ρ β).repr x.2 k := by
  simp [primeAxisOutputBasis, Basis.repr_reindex_apply, -Basis.repr_reindex]

/-- Coefficient of an active monomial product at the undeformed endpoint. -/
noncomputable def primeAxisActiveCoeff (ρ β : R) (a b k : Fin 2 × Fin m) : R :=
  (quadraticCoeff ρ a.1 b.1 k.1 * binomialCoeff β a.2 b.2 k.2).eval 1

/-- Compose the scalar splitting with the power-basis presentation of its second factor. -/
noncomputable def primeAxisProductEquiv {A : Type*} [CommRing A] [Algebra R A]
    (crt : BinomialAxis p (1 : R) ≃ₐ[R] R × A)
    (present : (QuadraticAxis ρ ⊗[R] BinomialAxis m β) ≃ₐ[R] A) :
    BinomialAxis p (1 : R) ≃ₐ[R] R × (QuadraticAxis ρ ⊗[R] BinomialAxis m β) :=
  crt.trans ((AlgEquiv.refl : R ≃ₐ[R] R).prodCongr present.symm)

variable [Fact p.Prime]
variable (hm : 0 < m) (e : BinomialAxis p (1 : R) ≃ₐ[R] R × (QuadraticAxis ρ ⊗[R] BinomialAxis m β))

/-- Matrix from cyclic coordinates to scalar and active coordinates. -/
noncomputable def primeAxisMatrix : Matrix (PrimeAxisRow m) (ZMod p) R :=
  LinearMap.toMatrix (primeCyclicBasis R p) (primeAxisOutputBasis hm ρ β) e.toLinearMap

/-- The inverse basis change recovers the cyclic coordinates. -/
noncomputable def primeAxisInvMatrix : Matrix (ZMod p) (PrimeAxisRow m) R :=
  LinearMap.toMatrix (primeAxisOutputBasis hm ρ β) (primeCyclicBasis R p) e.symm.toLinearMap

@[simp] theorem primeAxisInvMatrix_mul :
    primeAxisInvMatrix hm e * primeAxisMatrix hm e = 1 := by
  rw [primeAxisInvMatrix, primeAxisMatrix, ← LinearMap.toMatrix_comp]
  exact (show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id by apply LinearMap.ext; exact fun x => e.symm_apply_apply x) ▸
    LinearMap.toMatrix_id _

@[simp] theorem primeAxisMatrix_mul_inv :
    primeAxisMatrix hm e * primeAxisInvMatrix hm e = 1 := by
  rw [primeAxisInvMatrix, primeAxisMatrix, ← LinearMap.toMatrix_comp]
  exact (show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by apply LinearMap.ext; exact fun x => e.apply_symm_apply x) ▸
    LinearMap.toMatrix_id _

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeAxis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The prime-axis transform over the cyclotomic coefficient order at two

Select the separated roots and the two-orbit presentation over the coefficient
order. Applying a coefficient homomorphism then gives the very same transform
in either jet, including its inverse and the undeformed multiplication law.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module TensorProduct Matrix

local notation:max "O₂ " M:arg => CyclotomicCoefficients TwoLocalQuadratic M

/-- Chosen Fourier nodes and the accompanying binomial factor on a selected prime axis. -/
structure AtTwoPrimeAxis (M p : ℕ) [Fact p.Prime] (hM : Odd M) (hp : p % 4 = 3) (hp7 : 7 ≤ p) where
  root : (O₂ M)ˣ
  root_eq : (root : O₂ M) = AdjoinRoot.root (cyclotomic M TwoLocalQuadratic)^(M/((p-1)/2))
  root_pow : root^((p-1)/2) = 1
  separated : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((root : O₂ M)^i.val - (root : O₂ M)^j.val)
  factor : letI := atTwoCoefficients_nontrivial hM.pos
           AtTwoPrimeFactor (O₂ M) (PrimeAxisCosets.ofPrime p hp) root hp7

/-- All the data for the prime axis come from the single odd cyclotomic coefficient order. -/
noncomputable def atTwoPrimeAxis {M p : ℕ} [Fact p.Prime] (hM : Odd M)
    (hp : p % 4 = 3) (hp7 : 7 ≤ p) (hd : (p-1)/2 ∣ M) : AtTwoPrimeAxis M p hM hp hp7 := by
  letI := atTwoCoefficients_nontrivial hM.pos
  apply Classical.choice
  obtain ⟨u, heq, hu, hs, ⟨f⟩⟩ := atTwoCoefficients_primeFactor hM hp hp7 hd
  exact ⟨⟨u, heq, hu, hs, f⟩⟩

namespace AtTwoPrimeAxis

variable {M p : ℕ} [Fact p.Prime] {hM : Odd M} {hp : p % 4 = 3} {hp7 : 7 ≤ p}
  (a : AtTwoPrimeAxis M p hM hp hp7)

local notation "mₚ" => (p-1)/2
local notation "ρₚ" => (((p+1)/4 : ℕ) : O₂ M)

/-- Unit controlling the binomial relation on the active factor. -/
noncomputable abbrev beta : (O₂ M)ˣ := by
  letI := atTwoCoefficients_nontrivial hM.pos
  exact a.factor.beta

/-- Full cyclic algebra split into its scalar and nonscalar factors. -/
noncomputable def equiv : BinomialAxis p (1 : O₂ M) ≃ₐ[O₂ M]
    (O₂ M) × (QuadraticAxis ρₚ ⊗[O₂ M] BinomialAxis mₚ (a.beta : O₂ M)) := by
  letI := atTwoCoefficients_nontrivial hM.pos
  exact primeAxisProductEquiv (primeCyclicCRT _ _ (atTwoCoefficients_isUnit_odd M
    (primeAxis_odd_parameters hp).1)) a.factor.equiv

/-- The prime-axis transform before scalar extension to a jet. -/
noncomputable def forward : Matrix (PrimeAxisRow mₚ) (ZMod p) (O₂ M) := by
  letI := atTwoCoefficients_nontrivial hM.pos
  exact primeAxisMatrix (by omega) a.equiv

/-- The inverse prime-axis transform over the coefficient order. -/
noncomputable def backward : Matrix (ZMod p) (PrimeAxisRow mₚ) (O₂ M) := by
  letI := atTwoCoefficients_nontrivial hM.pos
  exact primeAxisInvMatrix (by omega) a.equiv

@[simp] theorem backward_mul_forward : a.backward * a.forward = 1 := by
  let := atTwoCoefficients_nontrivial hM.pos
  exact primeAxisInvMatrix_mul _ _

@[simp] theorem forward_mul_backward : a.forward * a.backward = 1 := by
  let := atTwoCoefficients_nontrivial hM.pos
  exact primeAxisMatrix_mul_inv _ _

section Map

variable {S : Type*} [CommRing S] (φ : O₂ M →+* S)

@[simp] theorem map_backward_mul_forward : a.backward.map φ * a.forward.map φ = 1 := by
  rw [← Matrix.map_mul, backward_mul_forward, Matrix.map_one] <;> simp

@[simp] theorem map_forward_mul_backward : a.forward.map φ * a.backward.map φ = 1 := by
  rw [← Matrix.map_mul, forward_mul_backward, Matrix.map_one] <;> simp

end Map

end AtTwoPrimeAxis

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeFrequency
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The residual prime-axis frequency blocks

After transforming the two signed orbits, the scalar row is grouped with
the two rows at frequency zero. Every other block consists of its two
active rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

variable {m : ℕ}

/-- The constant input and the scalar output belong to the zero-frequency block. -/
def primeAxisFrequency (hm : 0 < m) : Option (Fin 2 × Fin m) → Fin m
  | none => ⟨0,hm⟩
  | some (_,j) => j

/-- An explicit enumeration of the zero-frequency fiber. -/
def primeAxisZeroFiber (hm : 0 < m) :
    {a // primeAxisFrequency hm a = ⟨0,hm⟩} ≃ Option (Fin 2) where
  toFun a := a.val.map Prod.fst
  invFun
    | none => ⟨none, rfl⟩
    | some i => ⟨some (i,⟨0,hm⟩), rfl⟩
  left_inv := by
    rintro ⟨_ | ⟨i,j⟩, hj⟩
    · rfl
    · change j = ⟨0,hm⟩ at hj; subst j; rfl
  right_inv x := by cases x <;> rfl

/-- The two rows enumerate each nonzero-frequency fiber. -/
def primeAxisNonzeroFiber (hm : 0 < m) (j : Fin m) (hj : j.val ≠ 0) :
    {a // primeAxisFrequency hm a = j} ≃ Fin 2 where
  toFun
    | ⟨none,h⟩ => False.elim (hj ((congrArg Fin.val h).symm))
    | ⟨some (i,_),_⟩ => i
  invFun i := ⟨some (i,j), rfl⟩
  left_inv := by
    rintro ⟨_ | ⟨i,t⟩, ht⟩
    · exact False.elim (hj ((congrArg Fin.val ht).symm))
    · change t = j at ht; subst t; rfl
  right_inv _ := rfl

/-- Relabel the signed orbit rows by the pair of monomial rows without
changing their frequency. -/
def primeAxisSignedIndex (m : ℕ) :
    Option (Fin 2 × Fin m) ≃ PUnit.{1} ⊕ (Bool × Fin m) :=
  ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _)).trans
    ((Equiv.refl _).sumCongr (finTwoEquiv.prodCongr (Equiv.refl (Fin m))))

@[simp] theorem primeAxisSignedIndex_none (m : ℕ) :
    primeAxisSignedIndex m none = Sum.inl PUnit.unit := rfl

@[simp] theorem primeAxisSignedIndex_some (i : Fin 2) (j : Fin m) :
    primeAxisSignedIndex m (some (i,j)) = Sum.inr (finTwoEquiv i,j) := rfl

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Transform
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character transforms over splitting fields

The character table has characters as rows and group elements as columns.
The inverse uses the negative group element and divides by the group order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable (G K : Type*) [AddCommGroup G] [Field K]

variable [Fintype G]

/-- Under the splitting hypothesis the character group has the same order as the group. -/
theorem card_character (h : Admissible G K) : Fintype.card (Character G K) = Fintype.card G := by
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  simpa [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) K

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Cyclic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cyclic discrete Fourier transform

A primitive root orders the characters of `ZMod n` by frequencies in `Fin n`.
In that order the character transform and its inverse give the usual DFT matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {ζ : K}

/-- A primitive root of order `n` gives the manuscript's splitting hypothesis for `ZMod n`. -/
theorem admissible_zmod (hζ : IsPrimitiveRoot ζ n) : Admissible (ZMod n) K := by
  rw [Admissible, ZMod.card, ZMod.exponent]
  exact ⟨hζ.neZero'.out, ζ, hζ⟩

noncomputable def cyclicCharacter (hζ : IsPrimitiveRoot ζ n) (j : Fin n) :
    Character (ZMod n) K :=
  (AddChar.zmodChar n ((mem_rootsOfUnity n hζ.toRootsOfUnity.val).mp
    hζ.toRootsOfUnity.property)).toMonoidHom ^ j.val

theorem cyclicCharacter_natCast (hζ : IsPrimitiveRoot ζ n) (j : Fin n) (a : ℕ) :
    (cyclicCharacter hζ j (Multiplicative.ofAdd (a : ZMod n)) : K) = ζ ^ (j.val * a) := by
  simp only [cyclicCharacter, MonoidHom.pow_apply, AddChar.toMonoidHom_apply,
    toAdd_ofAdd, AddChar.zmodChar_apply', Units.val_pow_eq_pow_val,
    hζ.val_toRootsOfUnity_coe, ← pow_mul, Nat.mul_comm a j.val]

/-- Frequency `j` indexes the character `g ↦ ζ^(j*g)`. -/
noncomputable def cyclicCharacterEquiv (hζ : IsPrimitiveRoot ζ n) :
    Fin n ≃ Character (ZMod n) K :=
  Equiv.ofBijective (cyclicCharacter hζ) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro i j hij
      have he := congrArg (fun χ : Character (ZMod n) K =>
        (χ (Multiplicative.ofAdd ((1 : ℕ) : ZMod n)) : K)) hij
      rw [cyclicCharacter_natCast, cyclicCharacter_natCast, Nat.mul_one, Nat.mul_one] at he
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt he), by
      rw [Fintype.card_fin, card_character _ _ (admissible_zmod hζ), ZMod.card]⟩

/-- The positive-sign Fourier matrix of order `n`, in the chosen primitive root. -/
def dftMatrix {R : Type*} [Monoid R] (n : ℕ) (ζ : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j a => ζ ^ (j.val * a.val)

/-- The inverse DFT, whose entries use inverse roots and the free normalization `1/n`. -/
noncomputable def inverseDftMatrix (n : ℕ) (ζ : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a j => (n : K)⁻¹ * (ζ ^ (j.val * a.val))⁻¹

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeRawFourier
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed-orbit Fourier coordinates on the full prime cyclic algebra

The monomial at the zero residue stays in place. On each of the two signed
orbits, synthesis uses the negative-sign Fourier matrix and analysis uses
the positive-sign Fourier matrix divided by the orbit length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix Module Polynomial
open scoped BigOperators Kronecker

variable (R : Type*) [CommRing R] {p : ℕ} [Fact p.Prime] (C : PrimeAxisCosets p)

/-- One constant monomial and two equal-length signed rows. -/
abbrev AtTwoRawIndex (m : ℕ) := PUnit.{1} ⊕ (Bool × Fin m)

/-- Enumerate all residues, putting zero first and the signed power orbits next. -/
noncomputable def atTwoRawIndex : AtTwoRawIndex ((p-1)/2) ≃ ZMod p := by
  let e : PUnit ≃ {a : ZMod p // a = 0} :=
    ⟨fun _ => ⟨0,rfl⟩, fun _ => PUnit.unit, fun _ => rfl, fun a => Subtype.ext a.2.symm⟩
  exact (e.sumCongr (C.equiv.trans unitsEquivNeZero)).trans (Equiv.sumCompl (· = (0 : ZMod p)))

@[simp] theorem atTwoRawIndex_inl (v : PUnit) : atTwoRawIndex C (.inl v) = 0 := rfl

@[simp] theorem atTwoRawIndex_inr (ct : Bool × Fin ((p-1)/2)) :
    atTwoRawIndex C (.inr ct) = (C.equiv ct : ZMod p) := rfl

variable {R} {m : ℕ}

/-- A single Fourier matrix acting on each signed row, fixing the zero address. -/
def atTwoRawTransform (D : Matrix (Fin m) (Fin m) R) : Matrix (AtTwoRawIndex m) (AtTwoRawIndex m) R :=
  fromBlocks 1 0 0 ((1 : Matrix Bool Bool R) ⊗ₖ D)

theorem atTwoRawTransform_mul (D E : Matrix (Fin m) (Fin m) R) :
    atTwoRawTransform D * atTwoRawTransform E = atTwoRawTransform (D*E) := by
  simp [atTwoRawTransform, fromBlocks_multiply, ← mul_kronecker_mul]

@[simp] theorem atTwoRawTransform_one : atTwoRawTransform (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  simp [atTwoRawTransform]

theorem atTwoDft_leftInverse (u : Rˣ) (hm : IsUnit (m:R)) (hu : u^m = 1)
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ((↑hm.unit⁻¹ : R) • dftMatrix m (u : R)) * dftMatrix m (↑u⁻¹ : R) = 1 := by
  rw [Matrix.smul_mul]
  ext i j
  have hentry : (dftMatrix m (u:R) * dftMatrix m (↑u⁻¹ : R)) i j =
      if j = i then (m:R) else 0 := by
    rw [Matrix.mul_apply, ← cyclicCharacter_orthogonal u hu hs j i]
    apply Finset.sum_congr rfl
    intro t _
    simp [dftMatrix, ← inv_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
  rw [Matrix.smul_apply, hentry, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simpa only [ite_true, if_true, smul_eq_mul] using hm.val_inv_mul
  · simp [hij, Ne.symm hij]

local notation "mₚ" => ((p-1)/2 : ℕ)
variable (R) [Nontrivial R]

/-- The standard cyclic power basis in signed row order. -/
noncomputable def atTwoRawMonomialBasis : Basis (AtTwoRawIndex mₚ) R (BinomialAxis p (1:R)) :=
  (primeCyclicBasis R p).reindex (atTwoRawIndex C).symm

@[simp] theorem atTwoRawMonomialBasis_apply (i : AtTwoRawIndex mₚ) :
    atTwoRawMonomialBasis R C i = primeCyclicBasis R p (atTwoRawIndex C i) := by
  simp [atTwoRawMonomialBasis]

variable (u : Rˣ) (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
variable (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

include hu hs in
omit [Nontrivial R] [Fact p.Prime] in
theorem rawInverse :
    atTwoRawTransform ((↑hm.unit⁻¹ : R) • dftMatrix mₚ (u:R)) *
      atTwoRawTransform (dftMatrix mₚ (↑u⁻¹ : R)) = 1 := by
  rw [atTwoRawTransform_mul, atTwoDft_leftInverse u hm hu hs, atTwoRawTransform_one]

/-- Fourier-transform the two signed cycles inside the full cyclic algebra. -/
noncomputable def atTwoRawFourierBasis : Basis (AtTwoRawIndex mₚ) R (BinomialAxis p (1:R)) :=
  let b := atTwoRawMonomialBasis R C
  b.map (Matrix.toLinearEquiv b _ (Matrix.isUnit_det_of_left_inverse (rawInverse R u hm hu hs)))

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residual frequency blocks in the prime-axis conversion

After the two orbit transforms the input Fourier vectors and output
monomials are eigenvectors for the same operator on the CRT product.
Their transition matrix and its inverse act separately on each frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module TensorProduct Matrix

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
  {C : PrimeAxisCosets p} {u : Rˣ} {hp7 : 7 ≤ p}

local notation "mₚ" => (p - 1) / 2
local notation "Aₚ" => AdjoinRoot (cyclotomic p R)
local notation "ρₚ" => (((p + 1) / 4 : ℕ) : R)

variable (F : AtTwoPrimeFactor R C u hp7) (hpu : IsUnit (p : R))
  (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
  (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

omit [Fact p.Prime] in
theorem hpos (h7 : 7 ≤ p) : 0 < mₚ := by omega

/-- The raw orbital Fourier vectors in the common CRT product, indexed in output order. -/
noncomputable def primeAxisOrbitRows : Basis (PrimeAxisRow mₚ) R (R × Aₚ) :=
  ((atTwoRawFourierBasis R C u hm hu hs).map (primeCyclicCRT R p hpu).toLinearEquiv).reindex
    (primeAxisSignedIndex mₚ).symm

/-- The scalar and binomial-quadratic monomials viewed in the common CRT product. -/
noncomputable def primeAxisMonomialRows : Basis (PrimeAxisRow mₚ) R (R × Aₚ) :=
  (primeAxisOutputBasis (hpos hp7) ρₚ (F.beta:R)).map
    (((AlgEquiv.refl : R ≃ₐ[R] R)).prodCongr F.equiv).toLinearEquiv

noncomputable abbrev freqOp (C : PrimeAxisCosets p) : Module.End R (R × Aₚ) :=
  (LinearMap.id : Module.End R R).prodMap (primeAxisAction R p C.generator).toLinearMap

/-- The remaining matrix changes between the two sets of coordinates at each frequency. -/
noncomputable def primeAxisResidual : Matrix (PrimeAxisRow mₚ) (PrimeAxisRow mₚ) R :=
  (primeAxisMonomialRows F).toMatrix (primeAxisOrbitRows (C := C) (u := u) hpu hm hu hs)

/-- Its inverse changes from the monomials back to the orbital Fourier vectors. -/
noncomputable def primeAxisResidualInv : Matrix (PrimeAxisRow mₚ) (PrimeAxisRow mₚ) R :=
  (primeAxisOrbitRows (C := C) (u := u) hpu hm hu hs).toMatrix (primeAxisMonomialRows F)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeDecomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the full prime-axis coordinate changes

Index the cyclic powers by signed orbits. The forward conversion applies
two normalized orbit DFTs followed by changes of basis within frequencies.
The inverse conversion first inverts the frequency blocks and then
synthesizes the negative-sign Fourier vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Module Matrix Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
  {C : PrimeAxisCosets p} {u : Rˣ} {hp7 : 7 ≤ p}

local notation "mₚ" => ((p-1)/2 : ℕ)
local notation "Aₚ" => AdjoinRoot (cyclotomic p R)

variable (F : AtTwoPrimeFactor R C u hp7) (hpu : IsUnit (p:R))
  (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
  (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

/-- Match output row indices with the signed monomial addresses of the source. -/
noncomputable def primeAxisAddress (C : PrimeAxisCosets p) : PrimeAxisRow mₚ ≃ ZMod p :=
  (primeAxisSignedIndex mₚ).trans (atTwoRawIndex C)

noncomputable def cyclicRows (C : PrimeAxisCosets p) : Basis (PrimeAxisRow mₚ) R (R × Aₚ) :=
  ((atTwoRawMonomialBasis R C).map (primeCyclicCRT R p hpu).toLinearEquiv).reindex
    (primeAxisSignedIndex mₚ).symm

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointSplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier factors of the split endpoint

In the long jet the binomial nodes are a common unit multiple of the powers of a
Fourier root. Thus one diagonal scaling per monomial converts the entire evaluation
grid to a tensor of binary Vandermondes and Fourier matrices. Interpolation uses the
reciprocal scales, the inverse binary Vandermondes, and normalized inverse-root DFTs.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix Polynomial
open scoped BigOperators Kronecker

variable {A R σ : Type*} [CommRing A] [CommRing R] {m : ℕ}

/-- The Fourier nodes of a binomial after multiplying its roots by their common scale. -/
def scaledNodes (m : ℕ) (w ζ : Aˣ) (j : Fin m) : A := (w : A) * (ζ : A)^j.val

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix Fourier factorization

A Cooley–Tukey stage applies the smaller transforms on the two digit axes, with a
diagonal twiddle between the stages. The input packs the first digit at the low end,
and the output packs the second digit at the low end.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker

/-- The input digit ordering of a mixed-radix stage. -/
def radixInputIndex (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b a)))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixButterfly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two radix butterflies

The Fourier transforms on two and three coordinates factor into, respectively, two
and six transvections around an explicit diagonal. The identities even hold for
geometric evaluation at an arbitrary element of a commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*}

section Ring

variable [CommRing K]

/-- Pivots for the two-coordinate transform. -/
def radixTwoDiagonal (q : K) : Fin 2 → K := ![1, q - 1]

/-- Pivots for the three-coordinate transform. -/
def radixThreeDiagonal (q : K) : Fin 3 → K :=
  ![1, q - 1, (q ^ 2 - 1) * (q ^ 2 - q)]

end Ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BorrowedComposition
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of additive operations on borrowed registers

A word adding a matrix may use arbitrary occupied workspace. Four signed updates
through an occupied intermediate array add the product of two matrices and restore
both the intermediate array and the workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

/-- A word for `(x,y,w) ↦ (x,y+Ax,w)`, allowing the workspace `w` to be occupied. -/
abbrev AdditiveWord (W : Type) [Fintype W] [DecidableEq W] (d : ℕ) (A : Matrix Y X K) : Prop :=
  LayerWord d (fromBlocks (fromBlocks 1 0 A 1) 0 0 (1 : Matrix W W K))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DiagonalShear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Disjoint scalar shears on two arrays

Each coordinate pair has its own scalar transvection. The block-diagonal word
performs all pairs simultaneously, including the identity on pairs with zero coefficient.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Group the first and second registers of each coordinate pair into two arrays. -/
def pairArrays (I : Type) : (Σ _ : I, Fin 2) ≃ I ⊕ I where
  toFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  invFun := Sum.elim (fun i => ⟨i, 0⟩) (fun i => ⟨i, 1⟩)
  left_inv := by rintro ⟨i, k⟩; fin_cases k <;> rfl
  right_inv := by rintro (i | i) <;> rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GeometricNewton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Newton factorization of geometric evaluation matrices -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix Polynomial
open scoped Matrix

variable {K : Type*}

section Ring

variable [CommRing K]

/-- The monic Newton polynomial in column `j` of the change of basis. -/
noncomputable def geometricNewtonPolynomial (q : K) (j : ℕ) : K[X] :=
  ∏ k ∈ range j, (X - C (q ^ k))

/-- Evaluation in the Newton basis at the geometric nodes. -/
def geometricNewtonMatrix (a : ℕ) (q : K) : Matrix (Fin a) (Fin a) K :=
  Matrix.of fun i j ↦ ∏ k ∈ range j.val, (q ^ i.val - q ^ k)

/-- Product of the first `i` factors `1-q^k`, starting at `k=1`. -/
def geometricFactorial (q : K) (i : ℕ) : K :=
  ∏ k ∈ range i, (1 - q ^ (k + 1))

def newtonColumnFactor (q : K) (j : ℕ) : K :=
  (-1) ^ j * q ^ (j.choose 2)

end Ring

section Field

variable [Field K]

open ExactFourier.CoefficientTime

/-- The permitted invertible factors in the geometric Newton factorization. -/
inductive IsGridDiagonalOrToeplitz {a : ℕ} : Matrix (Fin a) (Fin a) K → Prop
  | diagonal (v : Fin a → K) (hv : ∀ i, v i ≠ 0) : IsGridDiagonalOrToeplitz (Matrix.diagonal v)
  | lower (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) : IsGridDiagonalOrToeplitz (truncMatrix a f)
  | upper (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) : IsGridDiagonalOrToeplitz (truncMatrix a f)ᵀ

end Field

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicFourierNewton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Newton factors over a protected coefficient domain

All inverses in the geometric Newton factorization are inverses of units of
the original ring. In particular the Fourier and inverse Fourier transforms
at a primitive root of unit order admit factorizations over that same ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix ExactFourier.CoefficientTime
open scoped Ring Matrix

variable {R : Type*} [CommRing R] {a : ℕ}

/-- The three kinds of protected factors. Lower and upper triangular Toeplitz
factors are normalized to have diagonal one. -/
inductive ProtectedNewtonFactor : Matrix (Fin a) (Fin a) R → Prop where
  | diagonal (d : Fin a → R) (hd : ∀ i, IsUnit (d i)) :
      ProtectedNewtonFactor (Matrix.diagonal d)
  | lower (f : PowerSeries R) (hf : f.constantCoeff = 1) :
      ProtectedNewtonFactor (truncMatrix a f)
  | upper (f : PowerSeries R) (hf : f.constantCoeff = 1) :
      ProtectedNewtonFactor (truncMatrix a f)ᵀ

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzWorkspace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Borrowed registers for triangular Toeplitz multiplication

The coefficient recursion implements the diagonal commutator. A product of
three additive shears and one signed interchange implements a simultaneous
Toeplitz map and inverse on two occupied arrays.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Ring
variable {K : Type*} [CommRing K]

def scalingCoeff (u : K) (h : PowerSeries K) (i : ℕ) : K :=
  if i = 0 then 1 else
    (∑ j : Fin i, scalingCoeff u h j.val * PowerSeries.coeff (i-j.val) h) * (u^i-1)⁻¹ʳ
termination_by i
decreasing_by exact j.isLt

open ExactFourier.CoefficientTime

/-- The diagonal basis change induced by scaling the series variable by `u`. -/
def scalingDiagonal (a : ℕ) (u : K) : Matrix (Fin a) (Fin a) K :=
  Matrix.diagonal fun i ↦ u ^ i.val

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TriangularToeplitzWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From additive Toeplitz operations to triangular Toeplitz factors

The commutator returns the partner array and every temporary register. The
bound on the number of slot pairs is uniform in the matrix size and field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open Matrix ExactFourier.CoefficientTime

variable {K : Type*} [CommRing K] {W I : Type} [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

def seriesOffsets (f : PowerSeries K) (k : ℤ) : K :=
  if 0 ≤ k then PowerSeries.coeff k.toNat f else 0

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeConversionWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Protected words for conversion on a whole prime cyclic axis

Both directions use the same number of layers and restore the workspace.
Two copies of the padded transform workspace suffice for the two signed rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix
open scoped Kronecker

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

namespace AtTwoPrimeAxis

variable {M p : ℕ} [Fact p.Prime] {hM : Odd M} {hp : p % 4 = 3} {hp7 : 7 ≤ p}
  (a : AtTwoPrimeAxis M p hM hp hp7)

/-- Reindexed cyclic addresses on which the square matrices act. -/
noncomputable def rowAddress (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    PrimeAxisRow ((p-1)/2) ≃ ZMod p := primeAxisAddress (PrimeAxisCosets.ofPrime p hp)

end AtTwoPrimeAxis

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoPrimeGridCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuits for conversion on the grid of prime cyclic axes

The two half-length rows on each prime axis use at most thirteen spare
registers per data register. The occupied-fibers theorem synchronizes all
axes in this same space ratio on the full grid. Restricting each layer to
jet coordinates produces circuits on the two-local base.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Matrix Polynomial
open scoped BigOperators

/-- Linear gate budget for either direction of the prime-grid conversion. -/
noncomputable def atTwoPrimeGridCost (β C : ℝ) (B N e h s : ℕ) : ℝ :=
  let D : ℕ := 243 * (84 + 6400*(1 + Nat.clog 2 (2+B)))
  let V : ℝ := 14*N
  D * (V*(40*e*h*convolutionEnvelope s) + (2*e*h)*(C*V*(1+Real.logb 2 V)^β))

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPrimes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing prime axes and jet coefficients

Given enough logarithmic mass of prime widths, choose distinct axes and a jet
length to place a length-`n` input in a box of volume between `8n` and `9n`.
This is the finite selection argument of Lemma `poly:lem:packing-parameters`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Real
open scoped BigOperators

section

/-- The volume, jet length, and axis count bounds in the packing lemma.
Here `B` can be a real cutoff. -/
structure PrimeJetPacking (P : Finset ℕ) (n e : ℕ) (B : ℝ) where
  axes : Finset ℕ
  axes_subset : axes ⊆ P
  axes_nonempty : axes.Nonempty
  jet : ℕ
  volume_lower : 8 * n ≤ (∏ p ∈ axes, p) * e * jet
  volume_upper : (∏ p ∈ axes, p) * e * jet ≤ 9 * n
  axes_le : (axes.card : ℝ) ≤ B
  jet_lower : B ≤ (jet : ℝ)
  jet_upper : (jet : ℝ) ≤ 8 * B ^ 2 + 1
  product_le : ∏ p ∈ axes, p ≤ n
  count_le : (axes.card : ℝ) ≤ 9 * log n / log (log n)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetAssembly_JetOpenAssemblyCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of the three open products at each split jet point

The common packing map is used twice. The return map combines the three
products and reduces each of the surviving rows modulo the fixed monic
power-basis relation. Only those reductions use fixed convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace JetAssembly

/-- Cost of the two packing maps and the return map for one split point of
power-basis degree `e` and jet height `h`. -/
noncomputable def blockCost (e h : ℕ) : ℕ :=
  2 * (2 * e * h) + (3 * (2 * (2 * e * h) - 1) +
    h * (6 * (2 * integralConvolutionCost e + e) + 2 * e))

end JetAssembly

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralProgramBuilder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running division-free integral programs on previously computed registers

The value of a register is the evaluation of its formal polynomial. Constants
and inputs can be loaded at no arithmetic cost. A weighted binary sum costs at
most two multiplications and one addition.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MatrixMultiplication.Arithmetic OAI.LinearAlgebra.SpectralBooks MvPolynomial

variable {I J : Type*} {r s : ℕ}

/-- Value of an integral register under an assignment of its inputs. -/
noncomputable def intRegisterValue (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (x : I → ℤ) (j : Fin r) : ℤ :=
  eval x (registerPolynomial p j)

/-- A register contains this function for every assignment of the inputs. -/
def IntAvailable (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (f : (I → ℤ) → ℤ) : Prop :=
  ∃ j : Fin r, ∀ x, intRegisterValue p x j = f x

/-- Extend the program within an additional operation budget while retaining
all previously available values. -/
abbrev IntCanExtend (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (cost : ℕ) (f : (I → ℤ) → ℤ) : Prop :=
  ∃ (m : ℕ) (z : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I m), z.cost ≤ p.cost + cost ∧
    (∀ u, IntAvailable p u → IntAvailable z u) ∧ IntAvailable z f

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDescentBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From open integral reductions to the convolution upper bound

Each open gate is an ordinary shorter convolution. Compiling it incurs its
actual integral circuit cost. The sum of the shorter lengths is at most 540
times the parent length. The normalized costs therefore obey the recurrence
used in the polynomial-convolution theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter

/-- The open reduction and pre/postprocessing estimates used in Section 9.
The child bound `s` controls both the actual shorter gates and the fixed-operand
convolutions charged to the linear input and output maps. -/
def IntegralOpenDescent (β : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (s : ℕ) (B : Type) (_ : Fintype B) (len : B → ℕ) (p : OpenConvolution ℤ n B len),
      0 < s ∧ Real.log s ≤ (Real.log n)^σ ∧
      (∀ i, 0 < len i ∧ len i ≤ s) ∧ (∑ i, len i) ≤ 540*n ∧ p.RealizesMultiple 1 ∧
      (p.linearCost : ℝ) / n ≤ C * (convolutionGauge β (Real.log n) +
        (Real.log (Real.log n))^3 * convolutionEnvelope s)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionBezout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer Bézout assembly of the three open reductions

A linear combination of open reductions keeps all their shorter convolutions
as separate gates. The prime lists give an odd first denominator and a
power of two as the greatest common divisor of the two other denominators.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

def selectCircuit {R J T : Type*} [Semiring R] (f : T → J) : Circuit R J T 0 :=
  ⟨.nil, fun i => .scaled 1 (.inl (f i))⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FractionFreeWires
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing rational coefficients in binary linear circuits

Store each rational wire multiplied by its own positive integer scale. Multiplying
by a literal adds its denominator to the scale. At a weighted sum, align the two
resulting scales by a common multiple. Both integer ratios become gate coefficients,
so every wire address and the exact number of binary gates are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {I O W : Type*} {r : ℕ}

/-- Addresses of both parents at every gate, with the weights erased. -/
def Program.wiring {R : Type*} : {r : ℕ} → Program R I r → Program Unit I r
  | _, .nil => .nil
  | _, .step p g => .step p.wiring ⟨g.left, g.right, (), ()⟩

/-- The address selected by an output, with its coefficient erased. -/
def Readout.wiring {R : Type*} : Readout R W → Readout Unit W
  | .zero => .zero
  | .scaled _ w => .scaled () w

/-- The wiring diagram includes the zero and selected readouts. -/
def Circuit.wiring {R : Type*} (p : Circuit R I O r) : Circuit Unit I O r :=
  ⟨p.program.wiring, fun o => (p.output o).wiring⟩

/-- Every weight used by the program has its reduced denominator in `S`. -/
def Program.DenominatorsIn : {r : ℕ} → Program ℚ I r → Submonoid ℕ → Prop
  | _, .nil, _ => True
  | _, .step p g, S => p.DenominatorsIn S ∧ g.leftCoeff.den ∈ S ∧ g.rightCoeff.den ∈ S

def Readout.DenominatorsIn (z : Readout ℚ W) (S : Submonoid ℕ) : Prop :=
  match z with
  | .zero => True
  | .scaled c _ => c.den ∈ S

def Circuit.DenominatorsIn (p : Circuit ℚ I O r) (S : Submonoid ℕ) : Prop :=
  p.program.DenominatorsIn S ∧ ∀ o, (p.output o).DenominatorsIn S

/-- A common-multiple rule for aligning scales within the permitted submonoid. -/
structure WireAlignment (S : Submonoid ℕ) where
  common : ℕ → ℕ → ℕ
  left_dvd (a b) : a ∣ common a b
  right_dvd (a b) : b ∣ common a b
  positive {a b} : 0 < a → 0 < b → 0 < common a b
  supported {a b} : a ∈ S → b ∈ S → common a b ∈ S

/-- Products work for arbitrary multiplicative submonoids. -/
def WireAlignment.product (S : Submonoid ℕ) : WireAlignment S where
  common := (· * ·)
  left_dvd := Nat.dvd_mul_right
  right_dvd a b := Nat.dvd_mul_left b a
  positive := Nat.mul_pos
  supported := S.mul_mem

/-- The manuscript's least-common-multiple scale at each sum. -/
def WireAlignment.lcm (S : Submonoid ℕ) (hlcm : ∀ {a b}, a ∈ S → b ∈ S → a.lcm b ∈ S) :
    WireAlignment S where
  common := Nat.lcm
  left_dvd := Nat.dvd_lcm_left
  right_dvd := Nat.dvd_lcm_right
  positive := Nat.lcm_pos
  supported := hlcm

def alignedWeight (c : ℚ) (d t : ℕ) : ℤ := (t / (c.den * d) : ℕ) * c.num

theorem alignedWeight_spec (c : ℚ) {d t : ℕ} (h : c.den * d ∣ t) :
    (alignedWeight c d t : ℚ) * d = t * c := by
  have hnum : (c.num : ℚ) = c * c.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr c.den_ne_zero)).mp c.num_div_den
  have ht := Nat.div_mul_cancel h
  have ht' : (↑(t / (c.den * d)) : ℚ) * (↑c.den * ↑d) = ↑t := by exact_mod_cast ht
  simp only [alignedWeight, Int.cast_mul, Int.cast_natCast, hnum]
  rw [← ht']
  ring

structure ClearedProgram (p : Program ℚ I r) (S : Submonoid ℕ) (D : I → ℕ) where
  program : Program ℤ I r
  wiring : program.wiring = p.wiring
  scale : Fin r → ℕ
  supported (j) : 0 < scale j ∧ scale j ∈ S
  agrees (x : I → ℤ) (j) :
    (program.value x j : ℚ) = scale j * p.value (fun i => (x i : ℚ) / D i) j

def clearProgram (S : Submonoid ℕ) (L : WireAlignment S)
    (D : I → ℕ) (hD : ∀ i, 0 < D i ∧ D i ∈ S) :
    {r : ℕ} → (p : Program ℚ I r) → p.DenominatorsIn S → ClearedProgram p S D
  | _, .nil, _ => ⟨.nil, rfl, Fin.elim0, (fun j => j.elim0), fun _ j => j.elim0⟩
  | _, .step p g, hg => by
    let q := clearProgram S L D hD p hg.1
    let d := Sum.elim D q.scale
    have hd (w) : 0 < d w ∧ d w ∈ S := by cases w with
      | inl i => exact hD i
      | inr j => exact q.supported j
    let a := g.leftCoeff.den * d g.left
    let b := g.rightCoeff.den * d g.right
    let t := L.common a b
    let k : BinaryGate ℤ _ := ⟨g.left, g.right,
      alignedWeight g.leftCoeff (d g.left) t, alignedWeight g.rightCoeff (d g.right) t⟩
    refine ⟨q.program.step k, ?_, Fin.cases t q.scale, ?_, ?_⟩
    · change Program.step q.program.wiring _ = Program.step p.wiring _
      rw [q.wiring]
    · refine Fin.cases ?_ q.supported
      exact ⟨L.positive (Nat.mul_pos g.leftCoeff.den_pos (hd _).1)
        (Nat.mul_pos g.rightCoeff.den_pos (hd _).1),
        L.supported (S.mul_mem hg.2.1 (hd _).2) (S.mul_mem hg.2.2 (hd _).2)⟩
    · intro x
      refine Fin.cases ?_ (q.agrees x)
      let y (i : I) := (x i : ℚ) / D i
      have hw (w) : ((Sum.elim x (q.program.value x) w : ℤ) : ℚ) =
          d w * Sum.elim y (p.value y) w := by cases w with
        | inl i => exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hD i).1.ne')).symm
        | inr j => exact q.agrees x j
      change ((k.eval (Sum.elim x (q.program.value x)) : ℤ) : ℚ) =
        t * g.eval (Sum.elim y (p.value y))
      simp only [BinaryGate.eval, k, Int.cast_add, Int.cast_mul, hw, ← mul_assoc, mul_add]
      rw [alignedWeight_spec g.leftCoeff (d := d g.left) (t := t) (L.left_dvd a b),
        alignedWeight_spec g.rightCoeff (d := d g.right) (t := t) (L.right_dvd a b)]

structure ClearedReadout (z : Readout ℚ W) (S : Submonoid ℕ) (D : W → ℕ) where
  readout : Readout ℤ W
  wiring : readout.wiring = z.wiring
  scale : ℕ
  supported : 0 < scale ∧ scale ∈ S
  agrees (x : W → ℤ) (y : W → ℚ) (h : ∀ w, (x w : ℚ) = D w * y w) :
    (readout.eval x : ℚ) = scale * z.eval y

def clearReadout (S : Submonoid ℕ) (D : W → ℕ) (hD : ∀ i, 0 < D i ∧ D i ∈ S) :
    (z : Readout ℚ W) → z.DenominatorsIn S → ClearedReadout z S D
  | .zero, _ => ⟨.zero, rfl, 1, ⟨by decide, S.one_mem⟩, by intros; simp [Readout.eval]⟩
  | .scaled c w, hc => by
    refine ⟨.scaled c.num w, rfl, c.den * D w,
      ⟨Nat.mul_pos c.den_pos (hD w).1, S.mul_mem hc (hD w).2⟩, ?_⟩
    intro x y h
    have hnum : (c.num : ℚ) = c * c.den :=
      (div_eq_iff (Nat.cast_ne_zero.mpr c.den_ne_zero)).mp c.num_div_den
    simp only [Readout.eval, Int.cast_mul, Nat.cast_mul]
    rw [h w, hnum]
    ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DenominatorPrimes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime support of cleared denominators

The first dyadic list has finitely many odd denominator primes. A second list
that avoids all of them has only a power of two in common with the first scale.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Denominators coprime to each member of a prescribed finite list. -/
def denominatorsAvoiding (L : Finset ℕ) : Submonoid ℕ where
  carrier := {d | ∀ p ∈ L, Nat.Coprime p d}
  one_mem' := by simp
  mul_mem' ha hb p hp := (ha p hp).mul_right (hb p hp)

@[simp] theorem mem_denominatorsAvoiding {L : Finset ℕ} {d : ℕ} :
    d ∈ denominatorsAvoiding L ↔ ∀ p ∈ L, Nat.Coprime p d := Iff.rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ReadoutAlignment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Aligning integral scales by free readouts

If the entries in an output block have individual integer scales, multiply each
readout by the product of the other scales in its block. This gives a common
scale for the block without adding gates. Products preserve positivity and
membership in the multiplicative submonoid used for clearing denominators.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} {s : ℕ}

/-- Scale every readout, keeping the straight-line program. -/
def Circuit.scaleReadouts [Semiring K] (p : Circuit K I O s) (a : O → K) :
    Circuit K I O s where
  program := p.program
  output o := match p.output o with
    | .zero => .zero
    | .scaled c w => .scaled (a o * c) w

/-- The extra integer multiplier for one entry with individual scale `T o`. -/
noncomputable def otherOutputScale [Fintype O] (T : O → ℕ) (o : O) : ℕ := by
  classical
  exact ∏ i ∈ Finset.univ.erase o, T i

variable {B : Type*} {F : B → Type*}

/-- The product of the individual scales in one output block. -/
def blockScale [∀ b, Fintype (F b)] (T : (Σ b, F b) → ℕ) (b : B) : ℕ :=
  ∏ u : F b, T ⟨b, u⟩

/-- Give all finite outputs one scale by changing their readout coefficients. -/
noncomputable def Circuit.alignOutputs [Fintype O] (p : Circuit ℤ I O s) (T : O → ℕ) :
    Circuit ℤ I O s :=
  p.scaleReadouts (fun o => (otherOutputScale T o : ℤ))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolutionClear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing the denominators of an open convolution reduction

The same cleared input map is used on each operand. On each shorter
convolution the two blocks have a common scale, whose square is the scale
of every coefficient passed to the output circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

/-- Use the least common multiple on a block whenever it is permitted by
the denominator support. A product works for an arbitrary submonoid. -/
noncomputable def supportedBlockScale {B : Type*} {F : B → Type*}
    [∀ b, Fintype (F b)] (S : Submonoid ℕ) (T : (Σ b, F b) → ℕ) (b : B) : ℕ := by
  classical
  let m := Finset.univ.lcm (fun i : F b => T ⟨b,i⟩)
  exact if m ∈ S then m else blockScale T b

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolutionBilinear
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bilinear coefficients of open convolution reductions -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- Run a program on vectors in an arbitrary module using its scalar coefficients. -/
def moduleValue : {s : ℕ} → Program R I s → (I → M) → Fin s → M
  | _, .nil, _ => Fin.elim0
  | _, .step p g, x =>
    let w := Sum.elim x (moduleValue p x)
    Fin.cases (g.leftCoeff • w g.left + g.rightCoeff • w g.right) (moduleValue p x)

def moduleEval {s : ℕ} (p : Circuit R I O s) (x : I → M) (o : O) : M :=
  match p.output o with
  | .zero => 0
  | .scaled c w => c • Sum.elim x (moduleValue p.program x) w

/-- The bilinear map taking two length-`n` vectors to the `k`th product coefficient. -/
def openConvBilinear (R : Type*) [CommRing R] (n : ℕ) (k : Fin (2*n-1)) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val = k.val then
    (LinearMap.mul R R).compl₁₂ (LinearMap.proj i) (LinearMap.proj j) else 0

@[simp] theorem openConvBilinear_apply (R : Type*) [CommRing R] (n : ℕ)
    (k : Fin (2*n-1)) (x y : Fin n → R) : openConvBilinear R n k x y = openConv R n x y k := by
  simp only [openConvBilinear, openConv, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> rfl

namespace OpenConvolution

variable {n : ℕ} {B : Type*} {len : B → ℕ}

def inputBlock (p : OpenConvolution R n B len) (b : B) :
    (Fin n → R) →ₗ[R] (Fin (len b) → R) :=
  LinearMap.pi fun i => moduleEval p.input (fun j => LinearMap.proj j) ⟨b, i⟩

/-- The output circuit combines the bilinear forms supplied by each open convolution gate. -/
def bilinear (p : OpenConvolution R n B len) (k : Fin (2*n-1)) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R :=
  moduleEval p.output (fun bk =>
    (openConvBilinear R (len bk.1) bk.2).compl₁₂ (inputBlock p bk.1) (inputBlock p bk.1)) k

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolution_OpenConvolutionBaseChange
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Change of coefficient ring for open convolution reductions

Each output of an open reduction is bilinear in its operands. Its values on the
pairs of standard basis vectors therefore determine it after any change of ring,
including specialization to positive characteristic or extension to a polynomial ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace OpenConvolution

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {B : Type*} {len : B → ℕ}

/-- Apply a ring map to both linear circuits of an open reduction. -/
def mapCoeff (p : OpenConvolution R n B len) (φ : R →+* S) : OpenConvolution S n B len :=
  ⟨p.inputSize, p.outputSize, p.input.mapCoeff φ, p.output.mapCoeff φ⟩

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of the three denominator-protected reductions

The odd prime support of the second root order fixes the protected primes of
the first dyadic list. Clearing that circuit then determines which primes the
second dyadic list must protect. Both lists may choose their wires and child
indices after the protected primes have been specified.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Filter

/-- An open reduction over the protected ring with a budget for the total
child length, the longest child, and the work of the two linear maps. -/
def ProtectedPackedList (n : ℕ) (L : Finset ℕ) (volume cutoff : ℕ) (work : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (len : B → ℕ)
    (p : OpenConvolution (protectedRationals L) n B len),
    p.RealizesMultiple 1 ∧ (∀ i, 0 < len i ∧ len i ≤ cutoff) ∧ (∑ i, len i) ≤ volume ∧
    (p.linearCost : ℝ) ≤ work

/-- The per-list estimate at a prime packing before taking a common bound on
the cutoff lengths and the logarithmic overhead. -/
noncomputable def PrimeJetPacking.listWork {P : Finset ℕ} {n e : ℕ} {B : ℝ}
    (pack : PrimeJetPacking P n e B) (C β : ℝ) (cutoff : ℕ) : ℝ :=
  C * n * (1 + log B)^2 * (((pack.axes.card : ℝ) + 1)^β +
    (1 + log (2 + pack.jet)) * convolutionEnvelope cutoff)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedWidthCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Using the whole array width in a synchronized kernel bound

An array of width at most a constant times the parent length can be charged
using its logarithm even when a synchronized kernel slot has many fewer
active axes. The extra logarithm of the prime-axis cutoff is absorbed by an
arbitrarily small increase of the exponent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Filter

/-- Before normalization, use the logarithm of the parent length as an upper
bound on the exponent of any shear tensor on its working array. -/
noncomputable def PrimeJetPacking.widthWork {P : Finset ℕ} {n e : ℕ} {B : ℝ}
    (pack : PrimeJetPacking P n e B) (C β : ℝ) (cutoff : ℕ) : ℝ :=
  C*n*(1+log B)^2*((1+logb 2 n)^β + (1+log (2+pack.jet))*convolutionEnvelope cutoff)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoCost_AtTwoCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate costs of the two-local packed transforms

Each tensor word is charged on its full working array including the borrowed
registers. At a fixed height the data widths of all the summands add to the
prime product. Taylor shifts, gathering, and the three child encoders share
the same per-coefficient budget.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace AtTwoCost

open Real Finset

/-- Work per entry of the unextended short jet in the packed budget. -/
noncomputable def rate (n r s : ℕ) (B β : ℝ) : ℝ :=
  (1+log B)^2 * ((1+logb 2 n)^β + (1+log (2+r))*convolutionEnvelope s)

/-- Uniform cost coefficient for one jet word. The largest workspace is
fourteen times the data width and the longest jet has height four times the short jet. -/
noncomputable def wordConstant (C β : ℝ) : ℝ :=
  4*14*8000000*(40 + 2*C*(1+logb 2 14)^β)

end AtTwoCost

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformationTransport
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of the integral deformation at the original endpoint

The map at one is the tensor product of the changes of generator on all
active axes. Its inverse gives the common input map for the two operands.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct PiTensorProduct

variable {A σ : Type*} [CommRing A]

/-- A family of algebra equivalences induces an algebra equivalence of its tensor products. -/
noncomputable def piTensorAlgCongr {S T : σ → Type*}
    [∀ i, CommRing (S i)] [∀ i, CommRing (T i)] [∀ i, Algebra A (S i)] [∀ i, Algebra A (T i)]
    (e : ∀ i, S i ≃ₐ[A] T i) : (⨂[A] i, S i) ≃ₐ[A] (⨂[A] i, T i) := by
  refine AlgEquiv.ofLinearEquiv (PiTensorProduct.congr fun i => (e i).toLinearEquiv) ?_ ?_
  · change PiTensorProduct.congr _ (PiTensorProduct.tprod A 1) = PiTensorProduct.tprod A 1
    simp [congr_tprod]
    rfl
  · intro x y
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      induction y using PiTensorProduct.induction_on with
      | smul_tprod s y =>
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, tprod_mul_tprod, congr_tprod,
          Pi.mul_apply, AlgEquiv.toLinearEquiv_apply, map_mul]
        rfl
      | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

@[simp] theorem piTensorAlgCongr_tprod {S T : σ → Type*} [∀ i, CommRing (S i)]
    [∀ i, CommRing (T i)] [∀ i, Algebra A (S i)] [∀ i, Algebra A (T i)]
    (e : ∀ i, S i ≃ₐ[A] T i) (x : ∀ i, S i) :
    piTensorAlgCongr e (PiTensorProduct.tprod A x) = PiTensorProduct.tprod A (fun i => e i (x i)) :=
  PiTensorProduct.congr_tprod ..

/-- Transport the active block by the indicated generator changes on each axis. -/
noncomputable def blockCongr {m : σ → ℕ} {c₁ c₂ b₁ b₂ : σ → A}
    (q : ∀ i, QuadraticAxis (c₁ i) ≃ₐ[A] QuadraticAxis (c₂ i))
    (b : ∀ i, BinomialAxis (m i) (b₁ i) ≃ₐ[A] BinomialAxis (m i) (b₂ i)) :
    Block m c₁ b₁ ≃ₐ[A] Block m c₂ b₂ :=
  piTensorAlgCongr fun i => Algebra.TensorProduct.congr (q i) (b i)

@[simp] theorem blockCongr_tprod_tmul {m : σ → ℕ} {c₁ c₂ b₁ b₂ : σ → A}
    (q : ∀ i, QuadraticAxis (c₁ i) ≃ₐ[A] QuadraticAxis (c₂ i))
    (b : ∀ i, BinomialAxis (m i) (b₁ i) ≃ₐ[A] BinomialAxis (m i) (b₂ i))
    (x : ∀ i, QuadraticAxis (c₁ i)) (y : ∀ i, BinomialAxis (m i) (b₁ i)) :
    blockCongr q b (PiTensorProduct.tprod A fun i => x i ⊗ₜ[A] y i) =
      PiTensorProduct.tprod A fun i => q i (x i) ⊗ₜ[A] b i (y i) := by
  simp [blockCongr]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse coordinate matrices at the original endpoint of the deformation -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module Matrix
open scoped BigOperators Kronecker

variable {A σ : Type*} [CommRing A]

variable [Fintype σ] [DecidableEq σ] [Nontrivial A]
variable {m : σ → ℕ} {c d a b : σ → A}

/-- The simultaneous rotation and scaling of the active generators. -/
noncomputable def transportGrid (m : σ → ℕ) (x : σ → A) (y w : σ → Aˣ) :
    Matrix (Address m) (Address m) A :=
  gridTensor fun i => !![1, x i; 0, (y i : A)] ⊗ₖ
    diagonal (fun j : Fin (m i) => (w i : A)^j.val)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoBlockProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The integral block product in undeformed coordinates

At the endpoint one, a sparse transport identifies the undeformed block with its
deformation over the short jet. At zero the Fourier nodes give independent products
in a common long jet. The same input transform is applied to both factors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix Polynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The two sparse maps at one and the Fourier-node maps at zero, with reciprocal
binomial scalings on the two sides of the near-one transport. -/
structure BlockProductTransforms (R σ : Type*) [CommRing R] (r H : ℕ) where
  transportScale : σ → (Jet R r)ˣ
  outputOffset : σ → Jet R r
  outputSlope : σ → (Jet R r)ˣ
  inputOffset : σ → Jet R r
  inputSlope : σ → (Jet R r)ˣ
  quadraticNodes : σ → Fin 2 → Jet R H
  binomialScale : σ → (Jet R H)ˣ

namespace BlockProductTransforms

variable {r H : ℕ} (T : BlockProductTransforms R σ r H) (m : σ → ℕ)
  (ζ : σ → (Jet R H)ˣ)

/-- Pull back the short-jet coordinates, shift to zero, and evaluate at the split nodes. -/
noncomputable def input (x : Address m → Jet R r) : Address m → Jet R H :=
  evaluationGrid m T.quadraticNodes (fun i => scaledNodes (m i) (T.binomialScale i) (ζ i)) *ᵥ
    ((specialize (0:R) H ∘ liftJet 1 r) ∘ (transportGrid m T.inputOffset T.inputSlope
      (fun i => (T.transportScale i)⁻¹) *ᵥ x))

/-- Interpolate pointwise products, read the short jet at one and restore the original basis. -/
noncomputable def output (x : Address m → Jet R H) : Address m → Jet R r :=
  transportGrid m T.outputOffset T.outputSlope T.transportScale *ᵥ
    (readAtOne H r ∘ (interpolationGrid m T.quadraticNodes
      (fun i => scaledNodes (m i) (T.binomialScale i) (ζ i)) *ᵥ x))

end BlockProductTransforms

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-parameter deformation of binomial blocks

The dyadic denominator-avoidance branch has one binomial per active axis.
A product of two basis monomials can wrap at most once on each axis.
Consequently a jet of length `2*r + card σ` recovers the product at one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R A σ : Type*} [CommRing R] [CommRing A]

/-- An exponent tuple in the power basis for the active binomials. -/
abbrev Address (m : σ → ℕ) := ∀ i, Fin (m i)

/-- The coefficient of a basis monomial in a product on one binomial axis. -/
def axisCoeff (β : R) {m : ℕ} (a b k : Fin m) : R :=
  if k.val = (a.val + b.val) % m then (if a.val + b.val < m then 1 else β) else 0

/-- Structure constants of a product of binomial algebras in its monomial basis. -/
def coeff [Fintype σ] (β : σ → R) (m : σ → ℕ) (a b k : Address m) : R :=
  ∏ i, axisCoeff (β i) (a i) (b i) (k i)

variable [Fintype σ] [DecidableEq σ]

/-- Tensor of the single-axis evaluation matrices. -/
noncomputable def evaluation (m : σ → ℕ) (v : ∀ i, Fin (m i) → R) :
    Matrix (Address m) (Address m) R := gridTensor fun i => vandermonde (v i)

/-- Tensor of the single-axis interpolation matrices. -/
noncomputable def interpolation (m : σ → ℕ) (v : ∀ i, Fin (m i) → R) :
    Matrix (Address m) (Address m) R := gridTensor fun i => (vandermonde (v i))⁻¹

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationTransport
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal transport at the two binomial deformation endpoints

Sending each generator to a scalar multiple of the original generator scales each
basis monomial by one fixed unit, independent of the inputs. This describes the
endpoint changes directly on the arrays used by the circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R σ : Type*} [CommRing R]

variable [Fintype σ]

/-- Change of generator on a power-basis coordinate array. -/
def scale (m : σ → ℕ) (w : σ → Rˣ) (x : Address m → R) (k : Address m) : R :=
  (∏ i, (w i : R) ^ (k i).val) * x k

@[simp] theorem scale_inverse (m : σ → ℕ) (w : σ → Rˣ) (x : Address m → R) :
    scale m w (scale m (fun i => (w i)⁻¹) x) = x := by
  funext k
  simp only [scale, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow, Units.mul_inv, one_pow,
    Finset.prod_const_one, one_mul]

@[simp] theorem inverse_scale (m : σ → ℕ) (w : σ → Rˣ) (x : Address m → R) :
    scale m (fun i => (w i)⁻¹) (scale m w x) = x := by
  simpa only [inv_inv] using scale_inverse m (fun i => (w i)⁻¹) x

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Split multiplication for the dyadic protected cover

Both operands undergo the same diagonal change at one, Taylor lift,
diagonal change at zero, and tensor Fourier transform. All transform
entries and inverse transform entries come from the base coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- A single precomputed jet multiplier at each address. -/
def scaleLinear (m : σ → ℕ) (w : σ → Rˣ) : (Address m → R) →ₗ[R] (Address m → R) :=
  LinearMap.pi fun k => (∏ i, (w i : R) ^ (k i).val) • LinearMap.proj k

@[simp] theorem scaleLinear_apply (m : σ → ℕ) (w : σ → Rˣ) (x : Address m → R) :
    scaleLinear m w x = scale m w x := rfl

variable [DecidableEq σ]

/-- The common linear map to the pointwise products, using a tensor transform over the base. -/
noncomputable def transformInput (m : σ → ℕ) {r H : ℕ} (u : σ → (Jet R r)ˣ)
    (v : σ → (Jet R H)ˣ) (ζ : ∀ i, Fin (m i) → R) :
    (Address m → Jet R r) →ₗ[R] (Address m → Jet R H) :=
  (((evaluation m ζ).map (algebraMap R (Jet R H))).mulVecLin.restrictScalars R).comp <|
    ((scaleLinear m v).restrictScalars R).comp <|
    (((specialize 0 H).toLinearMap.comp (liftJet 1 r)).compLeft (Address m)).comp
      ((scaleLinear m (fun i => (u i)⁻¹)).restrictScalars R)

/-- Invert the base transform, undo the scaling at zero, read the product at one,
and return to the original monomial coordinates. -/
noncomputable def transformOutput (m : σ → ℕ) {r H : ℕ} (u : σ → (Jet R r)ˣ)
    (v : σ → (Jet R H)ˣ) (ζ : ∀ i, Fin (m i) → R) :
    (Address m → Jet R H) →ₗ[R] (Address m → Jet R r) :=
  ((scaleLinear m u).restrictScalars R).comp <|
    ((readAtOne H r).compLeft (Address m)).comp <|
    ((scaleLinear m (fun i => (v i)⁻¹)).restrictScalars R).comp
      (((interpolation m ζ).map (algebraMap R (Jet R H))).mulVecLin.restrictScalars R)

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TaylorShiftPolynomial
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient recursion for denominator-free Taylor shifts

Write a polynomial of length `2n` as a low half plus a high half times `X^n`.
After translating the variable, the multiplier is `(X + C a)^n`, whose product
with the shifted high half is one ordinary open convolution over the base ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

variable {R : Type*} [CommRing R]

/-- A coefficient vector in ascending order of powers. -/
noncomputable def vectorPolynomial {n : ℕ} (x : Fin n → R) : R[X] :=
  ∑ i : Fin n, monomial i.val (x i)

/-- The coefficient of degree `k` after substituting `X + a` for `X`. -/
noncomputable def shiftedCoefficient (a : R) {n : ℕ} (x : Fin n → R) (k : ℕ) : R :=
  ((vectorPolynomial x).comp (X + C a)).coeff k

/-- Extend a finite vector by zeros to a new range of indices. -/
def taylorPad {S : Type*} [Zero S] {n m : ℕ} (x : Fin n → S) (j : Fin m) : S :=
  if h : j.val < n then x ⟨j.val, h⟩ else 0

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TaylorShiftCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Denominator-free Taylor shifts with a recursive convolution budget

For a block of length `2m` the two halves can be translated independently.
A single convolution with the fixed coefficient vector of `(X+C a)^m`
recovers the shifted high half before the two contributions are added.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

def padCircuit (n m : ℕ) : Circuit R (Fin n) (Fin m) 0 where
  program := .nil
  output i := if h : i.val < n then .scaled 1 (.inl ⟨i.val, h⟩) else .zero

def restrictOutputs {I O O' : Type*} {s : ℕ} (p : Circuit R I O s) (f : O' → O) :
    Circuit R I O' s := ⟨p.program, fun j => p.output (f j)⟩

abbrev ShiftAtCost (a : R) (n : ℕ) (bound : ℝ) : Prop :=
  ∃ (s : ℕ) (p : Circuit R (Fin n) (Fin n) s), (s : ℝ) ≤ bound ∧
    ∀ x k, p.eval x k = shiftedCoefficient a x k.val

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationTaylor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate circuits for the Taylor stages of jet deformation

An integer translation commutes with every additive coordinate decoder. Applying
the denominator-free Taylor circuit to each of the two scalar coordinates of
every cyclotomic coefficient implements both directions of the precision change.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped BigOperators Classical

noncomputable section

variable {R A S κ : Type*} [CommRing R] [CommRing A] [CommRing S]

/-- The scalar coefficients in a single cyclotomic row decode additively. -/
def jetRowDecoder (φ : R →+* S) (η : S) (m : S[X]) (e : ℕ) :
    (Fin 2 × Fin e → R) →+ AdjoinRoot m where
  toFun x := AdjoinRoot.mk m (ofFn e fun i => φ (x (0,i)) + η * φ (x (1,i)))
  map_zero' := by
    simp only [Pi.zero_apply, map_zero, mul_zero, add_zero]
    rw [show (fun _ : Fin e => (0:S)) = 0 from rfl, map_zero, map_zero]
  map_add' x y := by
    rw [← map_add, ← map_add]
    congr 2
    funext i
    simp only [Pi.add_apply, map_add, mul_add]
    abel

end

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationStages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate circuits for deformation stages

The two Taylor changes can change the number of jet coefficients. A row of either
change is independent of all other addresses. Each tensor generator scaling requires
one fixed jet multiplication at each address.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix

variable {R S I σ : Type*} [CommRing R] [CommRing S]

/-- A circuit on operand-order coordinate arrays implementing a map between two jet heights. -/
def JetStage (φ : R →+* S) (η : S) (M : S[X]) (e n N : ℕ)
    (f : (I → JetQuotient M n) → (I → JetQuotient M N)) (C : ℝ) : Prop :=
  ∃ g : ℕ, (g : ℝ) ≤ C ∧
    ∃ p : Circuit R (I × ((Fin n × Fin e) × Fin 2)) (I × ((Fin N × Fin e) × Fin 2)) g,
      ∀ x, jetOperandArray φ η M (p.eval x) = f (jetOperandArray φ η M x)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base gate counts for the two-local endpoint circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix

/-- Price a synchronized word on `w` addresses with `2*e*h` ground coordinates each. -/
noncomputable def atTwoWordCost (e h w cutoff d : ℕ) (β C : ℝ) : ℝ :=
  d*((w : ℝ)*(40*e*h*convolutionEnvelope cutoff) +
    (2*e*h)*(C*w*(1+Real.logb 2 w)^β))

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoCost_AtTwoPackedTransformCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform costs for the packed two-local transform

On each active sector, the short change of coordinates uses its data wires
and the long change uses fourteen times as many wires. The Taylor shift acts
only on the data wires. Summing over sectors counts the full grid once.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace AtTwoCost

open Deformation ConvolutionGrid Finset
open scoped Classical

variable {σ : Type*} [Fintype σ]

/-- Number of data rows in an active two-local sector. -/
noncomputable abbrev sectorWidth (p : σ → ℕ) (S : Finset σ) : ℕ :=
  Fintype.card (∀ i : S, Fin 2 × Fin ((p i.val-1)/2))

end AtTwoCost

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BoundedEliminationInduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting transvections in block elimination

Isolating a final coordinate with at most four transvections per remaining
coordinate gives a quadratic bound on the full diagonal factorization.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Matrix.TransvectionStruct

variable {R : Type*} [CommRing R]

def BoundedDiagonalReduction {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (bound : ℕ) : Prop :=
  ∃ (L L' : List (TransvectionStruct I R)) (D : I → R), L.length + L'.length ≤ bound ∧
    (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CharacterBasis
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character bases for translations

The positive Fourier transform diagonalizes every additive translation of a finite abelian
group. A symmetric identification of a group with its character group lets the same character
table act with either register as control in the two-phase construction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable (G K : Type*) [AddCommGroup G] [Field K] [Fintype G]

/-- In coordinates the translation sending the standard vector at `y` to the vector at
`y + x` pulls a coefficient function back along subtraction of `x`. -/
def translate (x : G) : (G → K) ≃ₗ[K] (G → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.subRight x)

omit [Fintype G] in
@[simp] theorem translate_apply (x : G) (v : G → K) (y : G) :
    translate G K x v y = v (y - x) := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two uniform estimates in the Fourier complexity theorem

The constants are quantified before both the group and the splitting field.
These definitions let the two proof components be stated and checked
independently. The lower estimate uses geometric border of uniquely solvable
feedback systems, and therefore applies to the usual circuit complexity too.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
universe u v

open Filter
open scoped Topology

/-- The uniform upper estimate of Theorem 1.1 for forward transforms. -/
def UniformFourierUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type u) (K : Type v) [AddCommGroup G] [Fintype G] [Field K],
      Admissible G K → 2 ≤ Fintype.card G →
      (complexity (fourierMatrix G K) : ℝ) ≤ C * Fintype.card G *
        (1 + Real.logb 2 (Fintype.card G)) ^ ((1 : ℝ)/2 + ε)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.Jacobsthal_Primes_IntervalPrimesDefinition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Erdos970

section

namespace Erdos970Dependency.SiegelWalfisz
open Finset

noncomputable def intervalPrimes (x H : ℝ) (q : ℕ) (r : ℤ) : Finset ℕ :=
  (range (⌊max (x+H) 0⌋₊+1)).filter (fun p =>
    p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+H ∧ Int.ModEq (q:ℤ) (p:ℤ) r)

end Erdos970Dependency.SiegelWalfisz

end

end Erdos970

end OAI
end

section
-- module Solutions.OAIQ556U.Jacobsthal_Primes_PrimeIntervalFlags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! q556 top-down cut: OpenAI's PrimeIntervalFlags with only its first section (the elementary
counting and logarithmic-integral lemmas the Fourier upper bound uses). Its later sections rest on
PrimeNumberTheoremAnd and are not ported. `logarithmicIntegral` is OpenAI's definition from
Jacobsthal/Primes/PrimeCountAbel (which imports PrimeNumberTheoremAnd), restated here under its own
name. -/

namespace OAI
namespace Erdos970
namespace ErdosPrimeInputs.PrimeCountAbel

noncomputable def logarithmicIntegral (x : ℝ) : ℝ := ∫ t in 2..x, 1 / Real.log t

end ErdosPrimeInputs.PrimeCountAbel
end Erdos970
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicProgressions
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dyadic prime counts in small arithmetic progressions

Apply the project's Siegel–Walfisz theorem at both ends of the dyadic
interval. The same estimate with modulus one compares each progression
directly with the total number of primes in that interval.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Filter Real
open Erdos970.Erdos970Dependency.SiegelWalfisz
open Erdos970.ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

/-- Primes in the half-open interval `(B/2,B]`. -/
def dyadicAxisPrimes (B : ℕ) : Finset ℕ := (Ioc (B / 2) B).filter Nat.Prime

@[simp] theorem mem_dyadicAxisPrimes {B p : ℕ} :
    p ∈ dyadicAxisPrimes B ↔ p.Prime ∧ B < 2 * p ∧ p ≤ B := by
  simp only [dyadicAxisPrimes, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, by omega, hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨by omega, hu⟩, hp⟩

/-- Dyadic primes whose predecessor is divisible by the given modulus. -/
def axisShiftFibre (B q : ℕ) : Finset ℕ := (dyadicAxisPrimes B).filter fun p => q ∣ p - 1

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionAtTwoProgression
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Filter Real
open Erdos970.Erdos970Dependency.SiegelWalfisz
open Erdos970.ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

/-- Dyadic primes at least seven whose predecessor has exactly one factor of two. -/
def atTwoDyadicPrimes (B : ℕ) : Finset ℕ :=
  (dyadicAxisPrimes B).filter fun p => p % 4 = 3 ∧ 7 ≤ p

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.TotientAsymptotic_UniformPrimePairBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! q556 top-down cut: OpenAI's uniform upper-bound sieve for prime pairs q, bq+1
(TotientAsymptotic/UniformPrimePairBound; its proof uses the Selberg sieve of PrimeNumberTheoremAnd)
is not ported here. `allShiftedPrimePairs` is OpenAI's definition (TotientAsymptotic/AllShiftedPrimePairs)
and the statement is kept verbatim and published as an Open leaf. -/

namespace OAI

noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

def allShiftedPrimePairs (b X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun q => q.Prime ∧ (b*q+1).Prime)

end TotientAsymptotic
end

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionShiftedPrimes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primes with smooth predecessors

The smoothness cutoff is real. We express the largest-prime-factor test by
quantifying over the finite set of prime divisors of the predecessor. The
Selberg estimate for the two linear polynomials is uniform in the cofactor.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology

section

/-- Odd primes up to the real cutoff with a prime factor of the predecessor
strictly above the smoothness threshold. -/
def roughPredecessorPrimes (B η : ℝ) : Finset ℕ :=
  ((Nat.primesLE ⌊B⌋₊).erase 2).filter fun p ↦
    ∃ q ∈ (p - 1).primeFactors, B ^ (1 - η) < (q : ℝ)

/-- Odd primes up to the real cutoff whose predecessor is smooth at the
threshold of Lemma `poly:lem:elementary-supply`. -/
def smoothPredecessorPrimes (B η : ℝ) : Finset ℕ :=
  ((Nat.primesLE ⌊B⌋₊).erase 2).filter fun p ↦
    ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ B ^ (1 - η)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingPrimes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supply of auxiliary primes for the Fourier working lengths

Even after deleting the radix and the field characteristic, the primes between
`t` and `t²` have product larger than `2^(t+1)` for all sufficiently large `t`.
Chebyshev's elementary estimates suffice for this use of the prime number theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

section

/-- The auxiliary primes between `t` and `t²`, excluding the two forbidden orders. -/
def workingPrimes (t a b : ℕ) : Finset ℕ :=
  (((Nat.primesLE (t ^ 2)).filter (t ≤ ·)).erase a).erase b

@[simp] theorem mem_workingPrimes {t a b p : ℕ} :
    p ∈ workingPrimes t a b ↔ p.Prime ∧ t ≤ p ∧ p ≤ t ^ 2 ∧ p ≠ a ∧ p ≠ b := by
  simp only [workingPrimes, mem_erase, mem_filter, Nat.mem_primesLE]
  tauto

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingLengths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coprime working lengths for the geometric-grid algorithm

A prefix of the available small primes is padded by a single radix power.
The chosen working length is within a factor of three of the requested
convolution length and all its factors are small and prime to the characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Polynomial

/-- The radix is three in characteristic two and two in every other characteristic. -/
noncomputable def fourierRadix (K : Type*) [Field K] : ℕ := if ringChar K = 2 then 3 else 2

/-- A factorization of the working length into small coprime orders. -/
structure WorkingFactors (K : Type*) [Field K] (a t : ℕ) where
  factors : Finset ℕ
  factor_ge : ∀ d ∈ factors, 2 ≤ d
  factor_le : ∀ d ∈ factors, d ≤ 3 * t ^ 2
  cast_ne_zero : ∀ d ∈ factors, (d : K) ≠ 0
  pairwise : (factors : Set ℕ).Pairwise Nat.Coprime
  lower : 2 * a ≤ ∏ d ∈ factors, d
  upper : (∏ d ∈ factors, d) < 6 * a

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionSmoothPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing smooth prime axes with a common root order

The order is the product of the largest prime powers at most `8B` for
primes through the smoothness threshold. Its logarithm is sublinear in
the input logarithm, even after including the jet arithmetic overhead.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Real Finset Filter
open scoped BigOperators Topology

/-- The common order from the proof of Theorem `poly:thm:transfer`. -/
def smoothRootOrder (B η : ℝ) : ℕ :=
  ∏ q ∈ Nat.primesLE ⌊B ^ (1 - η)⌋₊, q ^ Nat.log q ⌊8*B⌋₊

/-- The cutoff chosen at input logarithm `T` and prime supply constant `c`. -/
def smoothPackingCutoff (c T : ℝ) : ℕ := ⌈3*T/c⌉₊

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionOddRootOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The odd common root order for packing at characteristic two

For axes congruent to three modulo four, the half-predecessors are odd.
Their least common multiple and the largest admissible power of three give
an odd divisor of the smooth root order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The root order for the local packing at two. -/
def atTwoRootOrder (P : Finset ℕ) (B : ℕ) : ℕ :=
  Nat.lcm (P.lcm fun p ↦ (p - 1) / 2) (3 ^ Nat.log 3 (8 * B))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionAtTwoPrimes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selection and packing of the prime axes at two

For the descent over the rationals with odd denominators, choose primes
congruent to three modulo four. The two orbits on each axis have odd length.
The root order is formed before choosing the axes for the packed product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

/-- Dyadic primes at least seven, congruent to three modulo four, whose
predecessors are smooth at the given threshold. -/
noncomputable def atTwoEligiblePrimes (B : ℕ) (η : ℝ) : Finset ℕ :=
  atTwoDyadicPrimes B ∩ smoothPredecessorPrimes B η

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-convolution circuit estimate used for grid factors -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open ExactFourier.CoefficientTime

/-- Integral gate budget corresponding to the real estimate. -/
noncomputable def convolutionBudget (β C : ℝ) (n : ℕ) : ℕ :=
  ⌊C * n * (1 + Real.logb 2 n) ^ β⌋₊

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The power cutoff for the two disjoint prime lists

Taking the ceiling of `T ^ (1 + η / 3)` supplies enough primes while
preserving the short-operand and volume bounds in the transfer estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Real Filter
open scoped Topology

/-- The cutoff for the disjoint-list construction at input logarithm `T`. -/
def dyadicPackingCutoff (η T : ℝ) : ℕ := ⌈T ^ (1 + η / 3)⌉₊

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPrimeColoring
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coloring disjoint prime supports

Count red subsets of a finite set of colors. A disjoint ordered pair of supports
can be given its prescribed colors in exactly one out of every two to the power
of the sum of the support sizes colorings. This is the finite averaging step
of the two-lists lemma for dyadic convolution circuits.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

/-- The colors needed by an axis of prime order `p`. -/
def axisOddPrimeSupport (p : ℕ) : Finset ℕ := (p * (p - 1)).primeFactors.erase 2

@[simp] theorem mem_axisOddPrimeSupport {p l : ℕ} (hp : 2 ≤ p) :
    l ∈ axisOddPrimeSupport p ↔ l ≠ 2 ∧ l.Prime ∧ l ∣ p * (p - 1) := by
  have hn : p * (p - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp [axisOddPrimeSupport, Nat.mem_primeFactors_of_ne_zero hn]

/-- Eligible primes in the dyadic interval, with smooth predecessor. -/
noncomputable def dyadicEligibleAxes (B : ℕ) (η : ℝ) : Finset ℕ :=
  open Classical in (Ioc (B / 2) B).filter fun p => p.Prime ∧
    ∀ l ∈ (p - 1).primeFactors, (l : ℝ) ≤ (B : ℝ) ^ (1 - η)

@[simp] theorem mem_dyadicEligibleAxes {p B : ℕ} {η : ℝ} :
    p ∈ dyadicEligibleAxes B η ↔
      (B / 2 < p ∧ p ≤ B) ∧ p.Prime ∧
        ∀ l ∈ (p - 1).primeFactors, (l : ℝ) ≤ (B : ℝ) ^ (1 - η) := by
  simp [dyadicEligibleAxes]

/-- Ordered eligible pairs whose axis products have no common odd prime factor. -/
noncomputable def dyadicDisjointPairs (B : ℕ) (η : ℝ) : Finset (ℕ × ℕ) :=
  ((dyadicEligibleAxes B η) ×ˢ (dyadicEligibleAxes B η)).filter
    fun z => Disjoint (axisOddPrimeSupport z.1) (axisOddPrimeSupport z.2)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionRootOrders
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Root orders for the two lists of prime axes

The order for each list combines its predecessor lengths with the largest power
of two allowed by the transform width. Every odd prime dividing this order or
an axis length occurs in the support of a member of the list.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

/-- The transform order for a list of axes and maximum dyadic width `K`. -/
def axisRootOrder (axes : Finset ℕ) (K : ℕ) : ℕ :=
  Nat.lcm (2 ^ Nat.log 2 K) (axes.lcm (· - 1))

theorem axisRootOrder_pos {axes : Finset ℕ} (K : ℕ) (haxes : ∀ p ∈ axes, 2 ≤ p) :
    0 < axisRootOrder axes K := by
  apply Nat.lcm_pos (by positivity)
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun p hp => by have := haxes p hp; omega

theorem predecessor_dvd_axisRootOrder {axes : Finset ℕ} (K : ℕ) {p : ℕ} (hp : p ∈ axes) :
    p - 1 ∣ axisRootOrder axes K :=
  (dvd_lcm (f := (· - 1)) hp).trans (Nat.dvd_lcm_right _ _)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing two smooth, separated lists of Fourier axes

At the cutoff `B = ⌈T^(1+η/3)⌉`, even the cardinality bound for each
monochromatic list exceeds `2T`. This supplies the logarithmic mass for
the two applications of the jet packing lemma.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

/-- The cyclotomic extension degree fixed by a complete list, before packing. -/
noncomputable def listCyclotomicDegree (F : Type*) [Field F] (P : Finset ℕ) (B : ℕ) : ℕ :=
  Module.finrank F (CyclotomicField (axisRootOrder P (8*B)) F)

/-- Packing from one color list at its own cyclotomic degree. -/
structure DyadicAxisPacking (F : Type*) [Field F] (η : ℝ) (n B : ℕ) where
  pool : Finset ℕ
  eligible : pool ⊆ dyadicEligibleAxes B η
  order_dvd : axisRootOrder pool (8*B) ∣ smoothRootOrder B η
  packing : PrimeJetPacking pool n (listCyclotomicDegree F pool B) B
  short_log : log (6 * (listCyclotomicDegree F pool B : ℝ) * packing.jet) ≤ (log n) ^ (1-η/2)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPacking
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing ordinary convolution into a cyclic jet algebra

The three indices enumerate powers of a cyclotomic generator, the truncated
jet variable, and the cyclic variable. Inputs use only the lower half of each
range. Products of occupied monomials stay inside the basis, and coordinates
of equal mixed-radix address are added to recover the ordinary convolution.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

/-- The number of occupied input positions along an axis of length `k`. -/
def halfRadix (k : ℕ) : ℕ := (k + 1) / 2

lemma halfRadix_pos {k : ℕ} (hk : 0 < k) : 0 < halfRadix k := by unfold halfRadix; omega

lemma halfRadix_le (k : ℕ) : halfRadix k ≤ k := by unfold halfRadix; omega

/-- The lower halves have room for the prescribed input length. -/
theorem halfRadix_capacity {n e r N : ℕ} (hcap : 8*n ≤ e*r*N) :
    n ≤ halfRadix e * halfRadix r * halfRadix N := by
  have h (k : ℕ) : k ≤ 2*halfRadix k := by unfold halfRadix; omega
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (h e) (h r)) (h N)
  nlinarith only [hcap,h₁]

abbrev Address (e r N : ℕ) := Fin e × Fin r × Fin N

/-- The ordinary output index is the weighted sum of the three basis indices. -/
def packingAddress (e r : ℕ) {e' r' N' : ℕ} (v : Fin e' × Fin r' × Fin N') : ℕ :=
  v.1.val + halfRadix e * v.2.1.val + (halfRadix e * halfRadix r) * v.2.2.val

def unpackDigits {n e r N : ℕ} (he : 0 < e) (hr : 0 < r)
    (hcap : n ≤ halfRadix e * halfRadix r * halfRadix N) (i : Fin n) :
    Address (halfRadix e) (halfRadix r) (halfRadix N) :=
  ⟨⟨i.val % halfRadix e, Nat.mod_lt _ (halfRadix_pos he)⟩,
   ⟨(i.val / halfRadix e) % halfRadix r, Nat.mod_lt _ (halfRadix_pos hr)⟩,
   ⟨(i.val / halfRadix e) / halfRadix r, by
     rw [Nat.div_lt_iff_lt_mul (halfRadix_pos hr), Nat.div_lt_iff_lt_mul (halfRadix_pos he)]
     exact i.isLt.trans_le ((hcap).trans_eq (by ring))⟩⟩

lemma packingAddress_unpackDigits {n e r N : ℕ} (he : 0 < e) (hr : 0 < r)
    (hcap : n ≤ halfRadix e * halfRadix r * halfRadix N) (i : Fin n) :
    packingAddress e r (unpackDigits he hr hcap i) = i.val := by
  dsimp [packingAddress, unpackDigits]
  rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]

def widenDigits {e r N : ℕ} (v : Address (halfRadix e) (halfRadix r) (halfRadix N)) :
    Address e r N :=
  ⟨Fin.castLE (halfRadix_le e) v.1, Fin.castLE (halfRadix_le r) v.2.1, Fin.castLE (halfRadix_le N) v.2.2⟩

def addHalfDigits {k : ℕ} (a b : Fin (halfRadix k)) : Fin k :=
  ⟨a.val+b.val, by have ha := a.isLt; have hb := b.isLt; unfold halfRadix at *; omega⟩

def addDigits {e r N : ℕ} (v w : Address (halfRadix e) (halfRadix r) (halfRadix N)) :
    Address e r N := ⟨addHalfDigits v.1 w.1, addHalfDigits v.2.1 w.2.1, addHalfDigits v.2.2 w.2.2⟩

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n e r N : ℕ}

/-- Inject an ordinary input index into the lower halves of the three axes. -/
def packingInputPosition (he : 0 < e) (hr : 0 < r) (hcap : 8*n ≤ e*r*N) :
    Fin n ↪ (Fin e × Fin r × Fin N) where
  toFun i := widenDigits (unpackDigits he hr (halfRadix_capacity hcap) i)
  inj' i j h := by
    have hh := congrArg (packingAddress e r) h
    change packingAddress e r (unpackDigits he hr (halfRadix_capacity hcap) i) = packingAddress e r (unpackDigits he hr (halfRadix_capacity hcap) j) at hh
    simpa only [packingAddress_unpackDigits, Fin.val_inj] using hh

/-- The shared input packing in the three power coordinates. -/
def packConvolutionInput (b : Module.Basis (Fin e × Fin r × Fin N) R A)
    (he : 0 < e) (hr : 0 < r) (hcap : 8*n ≤ e*r*N) (x : Fin n → R) : A :=
  ∑ i, x i • b (packingInputPosition he hr hcap i)

/-- Gather every coefficient at a given ordinary output index, including carry
collisions between different full-size basis indices. -/
def gatherConvolutionOutput (b : Module.Basis (Fin e × Fin r × Fin N) R A) (k : ℕ) : A →ₗ[R] R :=
  ∑ p : Address e r N, if packingAddress e r p = k then b.coord p else 0

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix packing on the grid of prime cyclic axes

The cyclic factor in the packing is the additive group algebra of the whole
CRT grid. Its coordinate product is exactly cyclic convolution, and the
integer exponents in the packing basis map to the same residue on every axis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Module
open scoped BigOperators Classical

noncomputable section

variable {R J G : Type*} [CommRing R] [CommRing J] [Algebra R J] [AddCommMonoid G]
  {e r N n : ℕ}

/-- The two jet power coordinates and the group monomial form the full array basis. -/
def packingBasis (b : Basis (Fin e × Fin r) R J) (E : Fin N ≃ G) :
    Basis (Fin e × Fin r × Fin N) R (AddMonoidAlgebra J G) :=
  (b.smulTower ((AddMonoidAlgebra.basis G J).reindex E.symm)).reindex
    (Equiv.prodAssoc _ _ _)

/-- Number a tuple of residues by the Chinese remainder bijection. -/
def primeResidues {ι : Type*} [Fintype ι] (p : ι → ℕ) [NeZero (∏ i, p i)]
    (cop : Pairwise (Function.onFun Nat.Coprime p)) :
    Fin (∏ i, p i) ≃ (∀ i, ZMod (p i)) :=
  ((ZMod.finEquiv _).trans (ZMod.prodEquivPi p cop)).toEquiv

end
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoJetPowerBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Power coordinates of a truncated monogenic jet algebra -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Module Polynomial

noncomputable section

variable {S : Type*} [CommRing S] {m : S[X]} {e : ℕ}
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (r : ℕ)

def jetArrayEquiv : JetArray S e r ≃ₗ[S] JetQuotient m r :=
  LinearEquiv.ofBijective (jetQuotientLinear m e r) (jetQuotientValue_bijective hm hd he)

/-- Index the power basis by coefficient degree followed by jet degree. -/
def jetPowerBasis : Basis (Fin e × Fin r) S (JetQuotient m r) :=
  (Basis.ofEquivFun (jetArrayEquiv hm hd he r).symm).reindex (Equiv.prodComm _ _)

end
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the open convolutions for a family of jet products

A common circuit extracts the quadratic coordinates of the jets from each operand.
A return circuit recovers the ordinary product from the coordinates of the block
products. Between these circuits each block has precisely three open convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators

variable {R S B : Type*} [CommRing R] [CommRing S] [Fintype B]
variable {n : ℕ} {e h : B → ℕ}

/-- Input coordinates of the quadratic, cyclotomic, and jet power bases. -/
abbrev JetBlockInput (e h : B → ℕ) := Σ b, (Fin (h b) × Fin (e b)) × Fin 2

/-- Recovered block-product coordinates, in the order supplied by the jet decoder. -/
abbrev JetBlockOutput (e h : B → ℕ) := Σ b, (Fin 2 × Fin (h b)) × Fin (e b)

/-- The length of each of the three ordinary convolutions in a jet block. -/
def jetBlockLength (e h : B → ℕ) (j : B × Fin 3) : ℕ := 2 * e j.1 * h j.1

/-- Value of one jet in the output of the common operand circuit. -/
noncomputable def jetBlockValue (φ : R →+* S) (η : S) (m : B → S[X])
    (x : JetBlockInput e h → R) (b : B) : JetQuotient (m b) (h b) :=
  jetQuotientValue (m b) (quadraticJetArray φ η
    (fun i => x ⟨b, i, 0⟩) (fun i => x ⟨b, i, 1⟩))

/-- The return circuit recovers every ordinary convolution coefficient whenever
the supplied coordinates represent the products of the extracted jets. -/
def RecoversFromJetProducts (φ : R →+* S) (η : S) (m : B → S[X]) {a d : ℕ}
    (extract : Circuit R (Fin n) (JetBlockInput e h) a)
    (recover : Circuit R (JetBlockOutput e h) (Fin (2*n-1)) d) : Prop :=
  ∀ (x y : Fin n → R) (z : JetBlockOutput e h → R),
    (∀ b, jetOutputValueOver φ η (m b) (fun t => z ⟨b,t⟩) =
      jetBlockValue φ η m (extract.eval x) b * jetBlockValue φ η m (extract.eval y) b) →
    ∀ k, recover.eval z k = openConv R n x y k

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_PackedAssemblyProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the packed cyclic product from its split points

Every active sector certifies its own product. The inverse prime matrix
reassembles the sector products on the entire residue grid. This charges the
common input circuit twice and the return circuit once.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Matrix Polynomial
open scoped Classical BigOperators

variable {R T G B : Type*} [CommRing R] [CommRing T] [Fintype G] [Add G] [DecidableEq G]

/-- The two packed circuits and the transformations they realize, with the
combined budget for multiplying two arbitrary input arrays. -/
def HasGridProductCircuits (φ : R →+* T) (η : T) (M : T[X]) (G : Type*)
    [Fintype G] [Add G] [DecidableEq G] (e r : ℕ) (H : B → ℕ) (cost : ℝ) : Prop :=
  ∃ (a d : ℕ)
    (q : Circuit R (G × ((Fin r × Fin e) × Fin 2)) (JetBlockInput (fun _ : B => e) H) a)
    (t : Circuit R (JetBlockInput (fun _ : B => e) H) (G × ((Fin r × Fin e) × Fin 2)) d)
    (f : (G → JetQuotient M r) → ∀ b, JetQuotient M (H b))
    (j : (∀ b, JetQuotient M (H b)) → G → JetQuotient M r),
    ((2*a+d : ℕ) : ℝ) ≤ cost ∧
    (∀ x b, jetBlockValue φ η (fun _ => M) (q.eval x) b = f (jetOperandArray φ η M x) b) ∧
    (∀ x, jetOperandArray φ η M (t.eval x) = j (jetBlockValue φ η (fun _ => M) x)) ∧
    (∀ x y, j (f x * f y) = cyclicProduct x y)

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPackedBlockProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual active prime blocks over the two-local cyclotomic jets

Each subset uses the same long height and the roots of its chosen prime-axis
presentations. Its transforms recover exactly the product table used by the
prime-grid convolution in this sector.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped BigOperators Classical

local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic

variable {σ : Type*} [Fintype σ] {M : ℕ} {p : σ → ℕ} [∀ i, Fact (p i).Prime]
  {hM : Odd M} {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}
  (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))

/-- The axis generator extended to the long jet in the same coefficient tower. -/
noncomputable def AtTwoPrimeAxis.jetRoot {p : ℕ} [Fact p.Prime] {M : ℕ} {hM : Odd M}
    {hp : p % 4 = 3} {h7 : 7 ≤ p} (a : AtTwoPrimeAxis M p hM hp h7) (H : ℕ) :
    (IntegralJet M H)ˣ := Units.map (algebraMap (O₂ M) (IntegralJet M H)) a.root

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationCircuits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common dyadic block encoder and decoder

Each Fourier matrix acts at long precision. Its circuit is composed with the
two fixed diagonal scalings and the one Taylor circuit on each input/output path.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix

variable {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ] [DecidableEq σ]
variable {φ : R →+* S} {η : S} {M : S[X]} {e r H cutoff : ℕ}

/-- Coordinate charge for the two endpoint scalings and one shift on each of `W`
monomials. The shift starts at precision `n` and its target has precision `N`. -/
noncomputable def endpointCost (W e n N cutoff : ℕ) : ℝ :=
  W * (40*e*n + 40*e*N + 8*e*n*(1+Real.logb 2 n)) * convolutionEnvelope cutoff

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicPrimeOrbit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rader coordinates on the full orbit of nonzero residues

The cyclic group of unit residues acts transitively on the positive-power basis of
the prime cyclotomic quotient. Fourier transformation of that orbit diagonalizes
the generator over every coefficient ring with unit differences of the nodes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module Polynomial Submodule
open scoped BigOperators

variable {p : ℕ} [hp : Fact p.Prime]

/-- A primitive residue lists every nonzero exponent once. -/
structure PrimeAxisOrbit (p : ℕ) where
  generator : (ZMod p)ˣ
  order_generator : orderOf generator = p - 1
  equiv : Fin (p-1) ≃ (ZMod p)ˣ
  equiv_apply (t : Fin (p-1)) : equiv t = generator ^ t.val

def PrimeAxisOrbit.ofPrime (p : ℕ) [hp : Fact p.Prime] : PrimeAxisOrbit p := by
  classical
  let g := (IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)).choose
  have hg : orderOf g = Nat.card (ZMod p)ˣ := IsCyclic.exists_ofOrder_eq_natCard.choose_spec
  have hc : Fintype.card (ZMod p)ˣ = p - 1 := (Nat.prime_iff_card_units p).mp hp.out
  rw [Nat.card_eq_fintype_card, hc] at hg
  let f (i : Fin (p-1)) := g ^ i.val
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (hg.symm ▸ i.isLt) (hg.symm ▸ j.isLt) hij
  exact ⟨g, hg, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, by simp [hc]⟩), fun _ => rfl⟩

variable (R : Type*) [CommRing R] (C : PrimeAxisOrbit p)
local notation "m" => (p - 1)
local notation "A" => AdjoinRoot (cyclotomic p R)

def dyadicOrbitIndex : Unit × Fin m ≃ (ZMod p)ˣ := (Equiv.punitProd _).trans C.equiv

/-- The orbit is indexed as a singleton family for use with the cyclic Fourier basis. -/
def dyadicPrimeOrbitBasis : Basis (Unit × Fin m) R A :=
  (primeAxisResidueBasis R p).reindex (dyadicOrbitIndex C).symm

theorem dyadicPrimeOrbitBasis_apply (t : Fin m) :
    dyadicPrimeOrbitBasis R C ((), t) = primeAxisCharacter R p (C.equiv t) := by
  simp [dyadicPrimeOrbitBasis, dyadicOrbitIndex, primeAxisResidueBasis_apply]

theorem dyadicPrimeOrbit (c : Unit) (t : Fin m) :
    ((primeAxisAction R p C.generator).toLinearMap ^ t.val) (primeAxisCharacter R p 1) =
      dyadicPrimeOrbitBasis R C (c,t) := by
  cases c
  rw [← AlgEquiv.pow_toLinearMap, primeAxisAction_pow, dyadicPrimeOrbitBasis_apply]
  change primeAxisAction R p _ (primeAxisCharacter R p _) = _
  simp [C.equiv_apply]

theorem dyadicPrimeOrder :
    (primeAxisAction R p C.generator).toLinearMap ^ m = 1 := by
  rw [← AlgEquiv.pow_toLinearMap, primeAxisAction_pow, ← C.order_generator, pow_orderOf_eq_one]
  change ((primeAxisActionHom R p) 1).toLinearMap = _
  rw [map_one, AlgEquiv.one_toLinearMap]

variable (u : Rˣ)

/-- Lagrange resolvent for the character of the unit group indexed by `j`. -/
def dyadicPrimeFourier (j : Fin m) : A := orbitFourier (dyadicPrimeOrbitBasis R C) u () j

theorem dyadicPrimeFourier_eigen (hu : u^m = 1) (j : Fin m) :
    primeAxisAction R p C.generator (dyadicPrimeFourier R C u j) =
      (u : R)^j.val • dyadicPrimeFourier R C u j :=
  orbitFourier_eigen _ _ _ hu (dyadicPrimeOrder R C) _ (dyadicPrimeOrbit R C) () j

theorem exists_dyadicPrimeFourier_basis (hm : IsUnit ((m : ℕ) : R))
    (hu : u^m = 1) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ∃ b : Basis (Fin m) R A, ∀ j, b j = dyadicPrimeFourier R C u j := by
  have hmpos : 0 < m := by have := hp.out.two_le; omega
  obtain ⟨b,hb⟩ := exists_orbitFourier_basis _ _ _ hmpos hm hu (dyadicPrimeOrder R C) hs
    _ (dyadicPrimeOrbit R C)
  exact ⟨b.reindex (Equiv.punitProd _), fun j => (Basis.reindex_apply ..).trans (hb () j)⟩

theorem dyadicPrimeFourier_eigenspace (hm : IsUnit ((m : ℕ) : R))
    (hu : u^m = 1) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) (j : Fin m) :
    Module.End.eigenspace (primeAxisAction R p C.generator).toLinearMap ((u:R)^j.val) =
      span R {dyadicPrimeFourier R C u j} := by
  have hmpos : 0 < m := by have := hp.out.two_le; omega
  rw [eigenspace_eq_span_orbitFourier _ _ _ hmpos hm hu (dyadicPrimeOrder R C) hs _
    (dyadicPrimeOrbit R C) j]
  congr 1
  ext x
  change (∃ c : Unit, _ = x) ↔ x = _
  constructor
  · rintro ⟨⟨⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨(),rfl⟩

theorem dyadicPrimeFourier_zero (hmpos : 0 < m) :
    dyadicPrimeFourier R C u ⟨0, hmpos⟩ = -1 := by
  classical
  simp only [dyadicPrimeFourier, orbitFourier, pow_zero, inv_one, Units.val_one, one_pow,
    one_smul, dyadicPrimeOrbitBasis_apply]
  rw [C.equiv.sum_comp (fun a : (ZMod p)ˣ => primeAxisCharacter R p a)]
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun a => primeAxisCharacter R p a) (0 : ZMod p)
  rw [primeAxisCharacter_sum] at h
  rw [← (unitsEquivNeZero (G₀ := ZMod p)).sum_comp] at h
  simpa using eq_neg_of_add_eq_zero_left (show (∑ i : (ZMod p)ˣ, primeAxisCharacter R p i) + 1 = 0 by
    simpa [add_comm] using h.symm)


/-- Inverse orbit expansion. Only a Fourier matrix and the common scalar
`1 / (p-1)` occur in the coordinates of a nonzero input monomial. -/
theorem dyadicPrimeOrbit_fourierExpansion (hm : IsUnit ((m : ℕ) : R))
    (hu : u^m = 1) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (t : Fin m) :
    primeAxisCharacter R p (C.equiv t) =
      ∑ j : Fin m, ((↑hm.unit⁻¹ : R) * (u:R)^(j.val * t.val)) • dyadicPrimeFourier R C u j := by
  let σ := (primeAxisAction R p C.generator).toLinearMap
  let v := primeAxisCharacter R p 1
  have hbase := LinearMap.congr_fun (sum_cyclicProjector σ u
    (by have := hp.out.two_le; omega : 0 < m) hu hm hs) v
  have hsums (j : Fin m) : cyclicSpectralSum σ u m j.val v = dyadicPrimeFourier R C u j :=
    (orbitFourier_eq_sum _ _ σ _ (dyadicPrimeOrbit R C) () j).symm
  simp only [LinearMap.sum_apply, cyclicProjector, LinearMap.smul_apply, hsums,
    Module.End.one_apply] at hbase
  have hpow (j : Fin m) (k : ℕ) :
      (σ^k) (dyadicPrimeFourier R C u j) = (u:R)^(j.val*k) • dyadicPrimeFourier R C u j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      change _ • primeAxisAction R p C.generator _ = _
      rw [dyadicPrimeFourier_eigen R C u hu, smul_smul, ← pow_add, Nat.mul_succ]
  rw [← dyadicPrimeOrbitBasis_apply, ← dyadicPrimeOrbit R C () t]
  change (σ^t.val) v = _
  rw [← hbase, map_sum]
  simp only [map_smul, hpow, smul_smul]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimePresentation
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binomial presentation of the prime cyclotomic factor

A frequency-one resolvent has scalar order-`p-1` power and survives in every
reduced residue fiber. Its powers give unit rescalings of the Fourier basis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Polynomial Module Submodule
open scoped BigOperators

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem isUnit_scalar_of_unit_smul (f : A →ₗ[R] R) (hf : f 1 = 1)
    {r : R} {x : A} (h : IsUnit (r • x)) : IsUnit r := by
  have hinv : (r • x) * (↑h.unit⁻¹ : A) = 1 := h.mul_val_inv
  rw [smul_mul_assoc] at hinv
  have hmap := congrArg f hinv
  rw [map_smul, hf, smul_eq_mul] at hmap
  exact ⟨⟨r, _, hmap, (mul_comm ..).trans hmap⟩, rfl⟩

section Prime

variable {p : ℕ} [Fact p.Prime] (C : PrimeAxisOrbit p)
local notation "m" => (p - 1)
local notation "Aₚ" => AdjoinRoot (cyclotomic p R)
local notation "σₚ" => (primeAxisAction R p C.generator)

/-- The positive powers of the frequency-one vector form a basis with explicitly
unit diagonal change from the Rader Fourier basis; its zeroth power is one. -/
theorem exists_dyadicPrimeBinomialBasis (u : Rˣ) (hodd : 1 < m) (hpR : IsUnit (p : R))
    (hm : IsUnit ((m : ℕ) : R)) (hu : u^m = 1)
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ∃ (β : Rˣ) (Y : Aₚˣ) (scales : Fin m → Rˣ) (e : Basis (Fin m) R Aₚ),
      (Y : Aₚ) = dyadicPrimeFourier R C u ⟨1,hodd⟩ ∧
      (Y : Aₚ)^m = algebraMap R Aₚ β ∧
      (∀ j, e j = (Y : Aₚ)^j.val) ∧
      ∀ j, e j = (scales j : R) • dyadicPrimeFourier R C u j := by
  classical
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, hodd⟩
  obtain ⟨b,hb⟩ := exists_dyadicPrimeFourier_basis R C u hm hu hs
  have hbz : b z = -1 := (hb z).trans (dyadicPrimeFourier_zero R C u _)
  have hfix : Module.End.eigenspace (σₚ).toLinearMap 1 = span R {(-1 : Aₚ)} := by
    simpa [z, dyadicPrimeFourier_zero] using dyadicPrimeFourier_eigenspace R C u hm hu hs z
  have hY : σₚ (b o) = (u : R) • b o := by
    simpa [hb, o] using dyadicPrimeFourier_eigen R C u hu o
  have hinv : (b o)^m ∈ Module.End.eigenspace (σₚ).toLinearMap 1 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change σₚ ((b o)^m) = _
    rw [map_pow, hY, _root_.smul_pow, ← Units.val_pow_eq_pow_val, hu]
    rfl
  rw [hfix, mem_span_singleton] at hinv
  obtain ⟨a,ha⟩ := hinv
  have hβ : (b o)^m = algebraMap R Aₚ (-a) := by
    simpa [Algebra.smul_def] using ha.symm
  obtain ⟨hβu,hYu⟩ := primeAxis_isUnit_of_power_of_coord hpR b o (by simp) (by omega) hβ
  have hs₁ : b.repr 1 z = -1 := by
    have h := congrArg (fun x => b.repr x z) hbz
    simpa using (congrArg Neg.neg h).symm
  have hscale (j : Fin m) : ∃ l : Rˣ, (b o)^j.val = (l:R) • b j := by
    have he : (b o)^j.val ∈ Module.End.eigenspace (σₚ).toLinearMap ((u:R)^j.val) := by
      apply Module.End.mem_eigenspace_iff.mpr
      change σₚ ((b o)^j.val) = _
      rw [map_pow, hY, _root_.smul_pow]
    rw [dyadicPrimeFourier_eigenspace R C u hm hu hs j, ← hb, mem_span_singleton] at he
    obtain ⟨l,hl⟩ := he
    have hl' : IsUnit (l • b j) := hl ▸ hYu.pow _
    have hlU := isUnit_scalar_of_unit_smul (-b.coord z) (by simp [Basis.coord_apply, hs₁]) hl'
    exact ⟨hlU.unit, by simpa only [hlU.unit_spec] using hl.symm⟩
  choose l hl using hscale
  refine ⟨hβu.unit, hYu.unit, l, b.unitsSMul l, ?_, ?_, ?_, ?_⟩
  · simp [hb, o]
  · simpa only [hYu.unit_spec, hβu.unit_spec] using hβ
  · intro j
    rw [Basis.unitsSMul_apply, hYu.unit_spec, hl]
    rfl
  · intro j
    rw [Basis.unitsSMul_apply, hb]
    rfl

end Prime

/-- Evaluation of a binomial generator with a power basis is an algebra isomorphism. -/
def binomialPresentation {m : ℕ} (hm : 0 < m) [Nontrivial R]
    (β : R) (Y : A) (hY : Y^m = algebraMap R A β)
    (e : Basis (Fin m) R A) (he : ∀ j, e j = Y^j.val) :
    BinomialAxis m β ≃ₐ[R] A := by
  let f := AdjoinRoot.liftAlgHom ((X : R[X])^m - C β) (Algebra.ofId R A) Y
    (by simpa using sub_eq_zero.mpr hY)
  let b := binomialBasis hm β
  let l := b.equiv e (Equiv.refl _)
  have h : f.toLinearMap = l.toLinearMap := by
    apply b.ext
    intro j
    change f (b j) = l (b j)
    rw [Basis.equiv_apply, binomialBasis_apply, map_pow, AdjoinRoot.liftAlgHom_root]
    exact (he j).symm
  exact AlgEquiv.ofBijective f (show Function.Bijective f.toLinearMap by rw [h]; exact l.bijective)

@[simp] theorem binomialPresentation_root {m : ℕ} (hm : 0 < m) [Nontrivial R]
    (β : R) (Y : A) (hY : Y^m = algebraMap R A β)
    (e : Basis (Fin m) R A) (he : ∀ j, e j = Y^j.val) :
    binomialPresentation hm β Y hY e he (AdjoinRoot.root _) = Y :=
  AdjoinRoot.liftAlgHom_root ((X : R[X])^m - C β) (Algebra.ofId R A) Y (by simpa using sub_eq_zero.mpr hY)

end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The scalar and binomial coordinate change on a dyadic-list prime axis

The singleton coordinate receives the sum of all inputs. The nonscalar coordinates
are the Fourier transform on the multiplicative group, scaled by units and corrected
in the constant coefficient by the input at the zero address.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Polynomial Module
open scoped BigOperators

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime] (C : PrimeAxisOrbit p)
local notation "m" => (p - 1)
local notation "Aₚ" => AdjoinRoot (cyclotomic p R)

/-- A Rader Fourier transform on precisely the nonzero addresses. -/
def dyadicPrimeSums (u : Rˣ) (v : Fin m → R) (j : Fin m) : R :=
  ∑ t : Fin m, (u:R)^(j.val * t.val) * v t

omit [Nontrivial R] in
theorem dyadicPrime_transform_orbit (u : Rˣ) (hm : IsUnit ((m : ℕ) : R))
    (hu : u^m = 1) (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (v : Fin m → R) :
    ∑ t : Fin m, v t • primeAxisCharacter R p (C.equiv t) =
      ∑ j : Fin m, ((↑hm.unit⁻¹ : R) * dyadicPrimeSums u v j) • dyadicPrimeFourier R C u j := by
  simp_rw [dyadicPrimeOrbit_fourierExpansion R C u hm hu hs, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, dyadicPrimeSums, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The forward coordinate change, including the singleton axis, with the units used
by the inverse. It is an algebra isomorphism, so pointwise multiplication in the
two factors recovers cyclic multiplication. -/
theorem exists_dyadicPrimeCoordinates (u : Rˣ) (hodd : 1 < m) (hpR : IsUnit (p:R))
    (hm : IsUnit ((m : ℕ) : R)) (hu : u^m = 1)
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    ∃ (β : Rˣ) (d : Fin m → Rˣ)
        (e : BinomialAxis p (1 : R) ≃ₐ[R] R × BinomialAxis m (β:R)),
      (↑(d ⟨0,by omega⟩) : R) = -1 ∧
      ∀ (a : R) (v : Fin m → R),
        e (algebraMap R _ a + ∑ t : Fin m, v t • primeCyclicBasis R p (C.equiv t)) =
          (a + ∑ t, v t, algebraMap R _ a + ∑ j : Fin m,
            (((↑hm.unit⁻¹ : R) * dyadicPrimeSums u v j) * (d j : R)) •
              binomialBasis (by omega) (β:R) j) := by
  classical
  let z : Fin m := ⟨0, by omega⟩
  obtain ⟨β,Y,scales,b,_,hY,hbasis,hscale⟩ := exists_dyadicPrimeBinomialBasis C u hodd hpR hm hu hs
  let F := binomialPresentation (by omega) (β:R) (Y:Aₚ) hY b hbasis
  have hFw (j : Fin m) : F (binomialBasis (by omega) (β:R) j) = b j := by
    rw [binomialBasis_apply, map_pow, binomialPresentation_root, hbasis]
  have hFF (j : Fin m) : F.symm (dyadicPrimeFourier R C u j) =
      (↑(scales j)⁻¹ : R) • binomialBasis (by omega) (β:R) j := by
    apply F.injective
    rw [F.apply_symm_apply, map_smul, hFw, hscale, smul_smul, Units.inv_mul, one_smul]
  let E := (primeCyclicCRT R p hpR).trans ((AlgEquiv.refl : R ≃ₐ[R] R).prodCongr F.symm)
  refine ⟨β, fun j => (scales j)⁻¹, E, ?_, ?_⟩
  · have hbz := hscale z
    have hb₀ : b z = 1 := by simp [hbasis, z]
    have hγz : dyadicPrimeFourier R C u z = - b z := by
      rw [hb₀]
      exact dyadicPrimeFourier_zero R C u _
    rw [hγz] at hbz
    have hcast : (scales z : R) = -1 := by
      have h := congrArg (fun x => b.repr x z) hbz
      simp only [map_smul, map_neg, Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul, mul_neg, mul_one] at h
      linear_combination h
    have hUnits : scales z = -1 := Units.ext (by simpa using hcast)
    change (↑(scales z)⁻¹ : R) = -1
    rw [hUnits]
    simp
  · intro a v
    have hcrt (t : Fin m) := primeCyclicCRT_basis R p hpR (C.equiv t : ZMod p)
    change (AlgEquiv.refl.prodCongr F.symm) (primeCyclicCRT R p hpR _) = _
    rw [map_add, map_sum, AlgEquiv.commutes]
    simp only [map_smul, hcrt]
    apply Prod.ext
    · simp [Algebra.smul_def, Prod.fst_sum]
    · change F.symm (((algebraMap R (R × Aₚ)) a + ∑ t, v t • (1, primeAxisCharacter R p (C.equiv t))).2) = _
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
      rw [dyadicPrime_transform_orbit C u hm hu hs, map_add, map_sum]
      change F.symm (algebraMap R Aₚ a) + _ = _
      rw [AlgEquiv.commutes]
      simp only [map_smul, hFF, smul_smul]

end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeAxis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar extension of a dyadic-list prime-axis matrix

All choices in the binomial presentation are made over the coefficient order.
The same coefficient matrices then act on the two jet rings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Polynomial Module Matrix
open scoped BigOperators

/-- Chosen unit diagonal and binomial presentation for a prime axis. -/
structure DyadicPrimeAxis (R : Type*) [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime]
    (C : PrimeAxisOrbit p) (u : Rˣ) (hm : IsUnit ((p-1 : ℕ) : R)) where
  beta : Rˣ
  diagonal : Fin (p-1) → Rˣ
  equiv : BinomialAxis p (1 : R) ≃ₐ[R] R × BinomialAxis (p-1) (beta:R)
  diagonal_zero : (diagonal ⟨0, by have := (Fact.out : p.Prime).two_le; omega⟩ : R) = -1
  transform (a : R) (v : Fin (p-1) → R) :
    equiv (algebraMap R _ a + ∑ t, v t • primeCyclicBasis R p (C.equiv t)) =
      (a + ∑ t, v t, algebraMap R _ a + ∑ j,
        (((↑hm.unit⁻¹ : R) * dyadicPrimeSums u v j) * (diagonal j : R)) •
        binomialBasis (by have := (Fact.out : p.Prime).two_le; omega) (beta:R) j)

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]

/-- Choose the axis presentation from a separated system of roots. -/
def dyadicPrimeAxis (C : PrimeAxisOrbit p) (u : Rˣ) (hodd : 1 < p-1) (hpR : IsUnit (p:R))
    (hm : IsUnit ((p-1 : ℕ) : R)) (hu : u^(p-1) = 1)
    (hs : ∀ i j : Fin (p-1), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val)) :
    DyadicPrimeAxis R p C u hm := by
  apply Classical.choice
  obtain ⟨β,d,e,hz,ht⟩ := exists_dyadicPrimeCoordinates C u hodd hpR hm hu hs
  exact ⟨⟨β,d,e,hz,ht⟩⟩

namespace DyadicPrimeAxis

variable {C : PrimeAxisOrbit p} {u : Rˣ} {hm : IsUnit ((p-1 : ℕ) : R)}
    (a : DyadicPrimeAxis R p C u hm)
local notation "m" => (p-1)

theorem mpos : 0 < m := by have := (Fact.out : p.Prime).two_le; omega

/-- Power coordinates for the two target factors, with the scalar channel first. -/
def outputBasis : Basis (Option (Fin m)) R (R × BinomialAxis m (a.beta:R)) :=
  ((Basis.singleton PUnit.{1} R).prod (binomialBasis mpos (a.beta:R))).reindex
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm)

@[simp] theorem outputBasis_none (x) : a.outputBasis.repr x none = x.1 := by
  simp [outputBasis, Basis.repr_reindex_apply, -Basis.repr_reindex]

@[simp] theorem outputBasis_some (x) (k) :
    a.outputBasis.repr x (some k) = (binomialBasis mpos (a.beta:R)).repr x.2 k := by
  simp [outputBasis, Basis.repr_reindex_apply, -Basis.repr_reindex]

/-- Matrix of the chosen algebra map in cyclic and split power coordinates. -/
def forward : Matrix (Option (Fin m)) (ZMod p) R :=
  LinearMap.toMatrix (primeCyclicBasis R p) a.outputBasis a.equiv.toLinearMap

/-- Inverse matrix over the same base order. -/
def backward : Matrix (ZMod p) (Option (Fin m)) R :=
  LinearMap.toMatrix a.outputBasis (primeCyclicBasis R p) a.equiv.symm.toLinearMap

@[simp] theorem backward_mul_forward : a.backward * a.forward = 1 := by
  rw [backward, forward, ← LinearMap.toMatrix_comp]
  exact (show a.equiv.symm.toLinearMap.comp a.equiv.toLinearMap = LinearMap.id by
    apply LinearMap.ext; exact fun x => a.equiv.symm_apply_apply x) ▸ LinearMap.toMatrix_id _

@[simp] theorem forward_mul_backward : a.forward * a.backward = 1 := by
  rw [backward, forward, ← LinearMap.toMatrix_comp]
  exact (show a.equiv.toLinearMap.comp a.equiv.symm.toLinearMap = LinearMap.id by
    apply LinearMap.ext; exact fun x => a.equiv.apply_symm_apply x) ▸ LinearMap.toMatrix_id _

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

@[simp] theorem map_backward_mul_forward : a.backward.map φ * a.forward.map φ = 1 := by
  rw [← Matrix.map_mul, backward_mul_forward, Matrix.map_one] <;> simp

@[simp] theorem map_forward_mul_backward : a.forward.map φ * a.backward.map φ = 1 := by
  rw [← Matrix.map_mul, forward_mul_backward, Matrix.map_one] <;> simp

end Map
end DyadicPrimeAxis
end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWordLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a prime-orbit word by the scalar address -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix

variable {R : Type*} {m : ℕ}

/-- Extend an orbit matrix by the identity at the distinguished address. -/
def dyadicPrimeOrbitBlock [Zero R] [One R] (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Option (Fin m)) (Option (Fin m)) R
  | none, none => 1
  | some i, some j => A i j
  | _, _ => 0

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWordMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate matrix of the dyadic prime-axis splitting

The singleton coordinate records the augmentation. The nonzero addresses are
indexed in multiplicative-orbit order and the binomial basis is in frequency order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Forward coordinates for the scalar and binomial CRT summands. The address
`none` is the cyclic zero address on input and the augmentation on output. -/
def dyadicPrimeForwardMatrix (z : Fin m) (u : Rˣ) (hm : IsUnit (m : R))
    (d : Fin m → Rˣ) : Matrix (Option (Fin m)) (Option (Fin m)) R
  | none, _ => 1
  | some j, none => if j = z then 1 else 0
  | some j, some t => (↑hm.unit⁻¹ : R) * (d j : R) * (u : R) ^ (j.val * t.val)

end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWordMix
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The singleton and constant frequency in the dyadic prime transform

With orbit length `m = p - 1`, first add the orbit sum to the singleton.
Multiplying the constant frequency by `-p/m` and adding the new singleton then
gives the binomial constant coefficient. All other frequencies only need scaling.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The diagonal between the two row additions. -/
def dyadicPrimeScales (z : Fin m) (hm : IsUnit (m:R)) (hp : IsUnit ((m:R) + 1))
    (d : Fin m → Rˣ) : Option (Fin m) → Rˣ
  | none => 1
  | some j => if j = z then -(hp.unit * hm.unit⁻¹) else hm.unit⁻¹ * d j

/-- The seven-slot conversion on the Fourier registers, including the singleton. -/
def dyadicPrimeMix (z : Fin m) (hm : IsUnit (m:R)) (hp : IsUnit ((m:R) + 1))
    (d : Fin m → Rˣ) : Matrix (Option (Fin m)) (Option (Fin m)) R :=
  transvection (some z) none 1 *
    (diagonal (fun i => (dyadicPrimeScales z hm hp d i : R)) *
      transvection none (some z) 1)

end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The protected Gaussian cyclotomic coefficient tower

The relative minimal polynomial of a primitive root of unity over the
Gaussian rationals has Gaussian integer coefficients. Extending those
coefficients to the protected Gaussian order gives a monic presentation of
the same degree, embedded in the original cyclotomic field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

noncomputable section

/-- The field used to fix each dyadic list's relative cyclotomic degree. -/
abbrev GaussianRationals := FractionRing GaussianInt

/-- The standard Gaussian unit in the rational head field. -/
def gaussianI : GaussianRationals := algebraMap GaussianInt _ Zsqrtd.sqrtd

theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  simp [gaussianI, pow_two, ← map_mul, Zsqrtd.dmuld]

/-- The Gaussian order over the rationals avoiding the denominator primes in `L`. -/
def protectedGaussian (L : Finset ℕ) : Subalgebra (protectedRationals L) GaussianRationals :=
  Algebra.adjoin _ {gaussianI}

/-- The Gaussian coordinate in the protected order. -/
def protectedGaussianI (L : Finset ℕ) : protectedGaussian L :=
  ⟨gaussianI, Algebra.subset_adjoin (Set.mem_singleton _)⟩

theorem protectedGaussianI_sq (L : Finset ℕ) : protectedGaussianI L ^ 2 = -1 :=
  Subtype.ext gaussianI_sq

/-- Gaussian integers have coefficients in every protected Gaussian order. -/
def gaussianIntegerToProtected (L : Finset ℕ) : GaussianInt →+* protectedGaussian L :=
  Zsqrtd.lift ⟨protectedGaussianI L, by simpa [pow_two] using protectedGaussianI_sq L⟩

/-- The monic presentation cut out over the protected Gaussian order. -/
def protectedGaussianModulus (L : Finset ℕ) {M : ℕ} (ξ : CyclotomicField M GaussianRationals) :
    (protectedGaussian L)[X] :=
  (minpoly GaussianInt ξ).map (gaussianIntegerToProtected L)

/-- A positive integer avoiding all excluded primes is invertible throughout
the coefficient tower, including in jets of any length. -/
theorem protectedGaussian_isUnit_cast {L : Finset ℕ} (m : (protectedGaussian L)[X])
    {A : Type*} [CommRing A] (f : AdjoinRoot m →+* A)
    {k : ℕ} (hk : 0 < k) (hc : ∀ p ∈ L, p.Coprime k) : IsUnit (k : A) := by
  let φ := (f.comp (algebraMap _ (AdjoinRoot m))).comp (algebraMap (protectedRationals L) (protectedGaussian L))
  simpa using (isUnit_natCast_protectedRationals hk.ne' hc).map φ

/-- For a divisor of the common root order, the same Fourier nodes have
pairwise unit differences in the coefficient order and in every jet algebra. -/
theorem protectedGaussian_axisRoot {L : Finset ℕ} {m : (protectedGaussian L)[X]}
    [IsDomain (AdjoinRoot m)] {M k : ℕ} (hM : 0 < M) (hξ : IsPrimitiveRoot (AdjoinRoot.root m) M)
    (hc : ∀ p ∈ L, p.Coprime M) (hk : k ∣ M) {A : Type*} [CommRing A] (f : AdjoinRoot m →+* A) :
    ∃ u : Aˣ, (u : A) = f (AdjoinRoot.root m)^(M/k) ∧ u^k = 1 ∧
      ∀ i j : Fin k, i ≠ j → IsUnit ((u : A)^i.val - (u : A)^j.val) := by
  have hz : (cyclotomic M A).IsRoot (f (AdjoinRoot.root m)) := by
    change (cyclotomic M A).eval (f _) = 0
    rw [cyclotomic.eval_apply, (hξ.isRoot_cyclotomic hM).eq_zero, map_zero]
  obtain ⟨hpow,hs⟩ := Deformation.cyclotomicNodePowers hz hM (protectedGaussian_isUnit_cast m f hM hc) hk
  obtain ⟨u,hu⟩ := IsUnit.of_pow_eq_one hpow (Nat.pos_of_dvd_of_pos hk hM).ne'
  exact ⟨u,hu,Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hpow),
    by simpa only [hu] using hs⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous choice of the three packed prime lists

The progression at two and the disjoint dyadic lists may have different
smoothness exponents. The maximum of their two contraction exponents gives
a common cutoff for the recurrence, independent of the kernel exponent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Filter Finset

/-- The largest supported leaf length of a packed open reduction. -/
def PrimeJetPacking.childCutoff {P : Finset ℕ} {n e : ℕ} {B : ℝ}
    (pack : PrimeJetPacking P n e B) (k : ℕ) : ℕ := k*e*pack.jet

/-- The odd factors of this integer must avoid every protected prime in
the binary prime-axis conversion. -/
def DyadicAxisPacking.orderTimesVolume {F : Type*} [Field F] {η : ℝ} {n B : ℕ}
    (D : DyadicAxisPacking F η n B) : ℕ :=
  axisRootOrder D.pool (8*B) * (∏ p ∈ D.packing.axes, p)

theorem DyadicAxisPacking.orderTimesVolume_pos {F : Type*} [Field F] {η : ℝ} {n B : ℕ}
    (D : DyadicAxisPacking F η n B) : 0 < D.orderTimesVolume := by
  have hpr (p : ℕ) (hp : p ∈ D.pool) : p.Prime :=
    (mem_dyadicEligibleAxes.mp (D.eligible hp)).2.1
  exact Nat.mul_pos (axisRootOrder_pos _ fun p hp => (hpr p hp).two_le)
    (Finset.prod_pos fun p hp => (hpr p (D.packing.axes_subset hp)).pos)

/-- A choice of the three packings with all the width, root and cutoff
conditions used by the simultaneous descent. -/
structure ProtectedPackings (F : Type*) [Field F] (n : ℕ) (σ : ℝ) where
  B₀ : ℕ
  B : ℕ
  width₀ : 6 ≤ B₀
  width : 6 ≤ B
  cutoff₀ : (B₀ : ℝ) ≤ (log n)^2
  cutoff : (B : ℝ) ≤ (log n)^2
  P : Finset ℕ
  M : ℕ
  order_odd : Odd M
  three_dvd : ∀ k : ℕ, 3^k ≤ 8*B₀ → 3^k ∣ M
  atTwo : PrimeJetPacking P n M.totient B₀
  axis_spec : ∀ p ∈ atTwo.axes, p.Prime ∧ p ≤ B₀ ∧ 7 ≤ p ∧ p % 4 = 3 ∧ (p-1)/2 ∣ M
  η : ℝ
  first : DyadicAxisPacking F η n B
  second : DyadicAxisPacking F η n B
  separate : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ first.orderTimesVolume → ¬ l ∣ second.orderTimesVolume
  short : log (max (atTwo.childCutoff 8)
    (max (first.packing.childCutoff 6) (second.packing.childCutoff 6)) : ℕ) ≤ (log n)^σ

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientsPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients and Fourier nodes for a packed dyadic list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

noncomputable section

variable {η : ℝ} {n B : ℕ}

namespace DyadicAxisPacking

/-- The common root order is fixed before selecting the final axes from the pool. -/
def rootOrder (D : DyadicAxisPacking GaussianRationals η n B) : ℕ :=
  axisRootOrder D.pool (8*B)

theorem rootOrder_pos (D : DyadicAxisPacking GaussianRationals η n B) : 0 < D.rootOrder :=
  axisRootOrder_pos _ fun _ hp => (mem_dyadicEligibleAxes.mp (D.eligible hp)).2.1.two_le

theorem axis_properties (D : DyadicAxisPacking GaussianRationals η n B) (hB : 6 ≤ B)
    {p : ℕ} (hp : p ∈ D.packing.axes) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧ p-1 ∣ D.rootOrder := by
  have h := D.packing.axes_subset hp
  obtain ⟨⟨hl,hu⟩,hpr,_⟩ := mem_dyadicEligibleAxes.mp (D.eligible h)
  refine ⟨hpr, by omega, hu, predecessor_dvd_axisRootOrder _ h⟩

end DyadicAxisPacking

/-- A single coefficient order, with the forbidden-prime and packing data used
at each stage of one dyadic open list. -/
structure DyadicCoefficientTower (D : DyadicAxisPacking GaussianRationals η n B) (L : Finset ℕ) where
  modulus : (protectedGaussian L)[X]
  monic : modulus.Monic
  degree_eq : modulus.natDegree = listCyclotomicDegree GaussianRationals D.pool B
  domain : IsDomain (AdjoinRoot modulus)
  primitive : IsPrimitiveRoot (AdjoinRoot.root modulus) D.rootOrder
  gaussian : AdjoinRoot.root modulus ^ (D.rootOrder/4) =
    algebraMap _ (AdjoinRoot modulus) (protectedGaussianI L)
  width : 6 ≤ B
  protected_prime : ∀ l ∈ L, l.Prime
  protected_coprime : ∀ l ∈ L, l.Coprime D.orderTimesVolume

namespace DyadicCoefficientTower

variable {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ} (T : DyadicCoefficientTower D L)

/-- The coefficient order acts on every jet in both endpoints of the deformation. -/
abbrev Order := AdjoinRoot T.modulus

theorem degree_pos : 0 < listCyclotomicDegree GaussianRationals D.pool B := by
  let : NeZero D.rootOrder := ⟨D.rootOrder_pos.ne'⟩
  let : FiniteDimensional GaussianRationals (CyclotomicField D.rootOrder GaussianRationals) :=
    IsCyclotomicExtension.finite_of_singleton D.rootOrder GaussianRationals _
  exact Module.finrank_pos (R := GaussianRationals) (M := CyclotomicField D.rootOrder GaussianRationals)

theorem order_dvd_orderTimesVolume : D.rootOrder ∣ D.orderTimesVolume :=
  dvd_mul_right D.rootOrder _

theorem unit_cast {k : ℕ} (hk : k ∣ D.orderTimesVolume) :
    IsUnit (k : T.Order) := by
  exact protectedGaussian_isUnit_cast T.modulus (RingHom.id _) (Nat.pos_of_dvd_of_pos hk D.orderTimesVolume_pos)
    (fun l hl => (T.protected_coprime l hl).coprime_dvd_right hk)

/-- All transform divisors and their Fourier nodes work over every algebra receiving the order. -/
theorem transform_nodes {k : ℕ} (hk : k ∣ D.rootOrder) {A : Type*} [CommRing A] (f : T.Order →+* A) :
    IsUnit (k : A) ∧ ∃ u : Aˣ, (u : A) = f (AdjoinRoot.root T.modulus)^(D.rootOrder/k) ∧
      u^k = 1 ∧ ∀ i j : Fin k, i ≠ j → IsUnit ((u : A)^i.val - (u : A)^j.val) := by
  let := T.domain
  have hdiv : D.rootOrder ∣ D.orderTimesVolume := order_dvd_orderTimesVolume
  exact ⟨by simpa using (T.unit_cast (hk.trans hdiv)).map f,
    protectedGaussian_axisRoot D.rootOrder_pos T.primitive
      (fun l hl => (T.protected_coprime l hl).coprime_dvd_right hdiv) hk f⟩

theorem axis_unit {p : ℕ} (hp : p ∈ D.packing.axes) {A : Type*} [CommRing A] (f : T.Order →+* A) :
    IsUnit (p : A) := by
  have hd := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  simpa using (T.unit_cast (hd.trans (dvd_mul_left _ D.rootOrder))).map f

end DyadicCoefficientTower
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicCoefficientsAxis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The concrete prime-axis presentations of a protected dyadic list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Deformation

noncomputable section

variable {η : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ}
    (T : DyadicCoefficientTower D L) {p : ℕ} (hp : p ∈ D.packing.axes)

include T hp

theorem axis_prime : p.Prime := (D.axis_properties T.width hp).1

theorem axis_large : 1 < p-1 := by have := (D.axis_properties T.width hp).2.1; omega

theorem predecessor_dvd : p-1 ∣ D.rootOrder := (D.axis_properties T.width hp).2.2.2

theorem axisPredecessorUnit : IsUnit ((p-1 : ℕ) : T.Order) :=
  (T.transform_nodes (T.predecessor_dvd hp) (RingHom.id _)).1

/-- A chosen system of powers in the unit group of the residue classes. -/
def axisOrbit : PrimeAxisOrbit p := by
  let : Fact p.Prime := ⟨T.axis_prime hp⟩
  exact PrimeAxisOrbit.ofPrime p

/-- The unit lifting the chosen predecessor root in the coefficient order. -/
def axisRoot : T.Orderˣ := (T.transform_nodes (T.predecessor_dvd hp) (RingHom.id _)).2.choose

theorem axisRoot_pow : (T.axisRoot hp)^(p-1) = 1 :=
  (T.transform_nodes (T.predecessor_dvd hp) (RingHom.id _)).2.choose_spec.2.1

theorem axisRoot_separate : ∀ i j : Fin (p-1), i ≠ j →
    IsUnit ((T.axisRoot hp : T.Order)^i.val - (T.axisRoot hp : T.Order)^j.val) :=
  (T.transform_nodes (T.predecessor_dvd hp) (RingHom.id _)).2.choose_spec.2.2

/-- The single chosen presentation used by both operand circuits and the return circuit. -/
def primeAxis [Fact p.Prime] [Nontrivial T.Order] :
    DyadicPrimeAxis T.Order p (T.axisOrbit hp) (T.axisRoot hp) (T.axisPredecessorUnit hp) :=
  dyadicPrimeAxis (T.axisOrbit hp) (T.axisRoot hp) (T.axis_large hp)
    (T.axis_unit hp (RingHom.id _)) (T.axisPredecessorUnit hp) (T.axisRoot_pow hp)
    (T.axisRoot_separate hp)

end

end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicCoefficientsBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered power coordinates for dyadic-list packing and jet circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Polynomial Module

noncomputable section

variable {η : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ}
    (T : DyadicCoefficientTower D L)

local notation "e" => listCyclotomicDegree GaussianRationals D.pool B

def arrayEquiv (r : ℕ) : JetArray (protectedGaussian L) e r ≃ₗ[protectedGaussian L]
    JetQuotient T.modulus r :=
  LinearEquiv.ofBijective (jetQuotientLinear T.modulus e r)
    (jetQuotientValue_bijective T.monic T.degree_eq degree_pos)

/-- The packing indices give the coefficient-generator power first and the jet power second. -/
def packedBasis (r : ℕ) :
    Basis (Fin e × Fin r) (protectedGaussian L) (JetQuotient T.modulus r) :=
  (Basis.ofEquivFun (T.arrayEquiv r).symm).reindex (Equiv.prodComm _ _)

end
end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicPrimeWordReindex
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.map_backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.map_forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relabeling the occupied prime-axis word

The nonzero cyclic powers use multiplicative-orbit order, while the output
binomial basis uses frequency order. Independent row and column label changes
use one monomial slot and preserve the original contents of the workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {I J W : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
  {d : ℕ} {A : Matrix I I R}

namespace PrimeAxisOrbit

variable {p : ℕ} [Fact p.Prime] (C : PrimeAxisOrbit p)

/-- Extend the multiplicative orbit by the zero address to index the cyclic columns. -/
noncomputable def optionEquiv : Option (Fin (p-1)) ≃ ZMod p :=
  (Equiv.optionSubtype (0 : ZMod p)).symm (C.equiv.trans unitsEquivNeZero)

@[simp] theorem optionEquiv_none : C.optionEquiv none = 0 := rfl

@[simp] theorem optionEquiv_some (t : Fin (p-1)) :
    C.optionEquiv (some t) = (C.equiv t : ZMod p) := rfl

end PrimeAxisOrbit

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeJetPacking_DyadicPackedAssemblyCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The volume and linear work of the split products in a protected list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeJetPacking

open Real
open scoped BigOperators

variable {P L : Finset ℕ} {n e : ℕ} {B C β : ℝ} (pack : PrimeJetPacking P n e B)

/-- A split point records the active prime axes and one non-scalar frequency on
each of them. This includes one point for the sector with no active axes. -/
abbrev DyadicPoint := Σ S : Finset pack.axes, (i : S) → Fin (i.val.val - 1)

end PrimeJetPacking

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicTransformCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Costs of dyadic deformation at the two jet centers

In each direction a sector uses one Taylor shift, one short-jet scaling, and
one long-jet scaling. The degree-volume bound controls their total over all
sectors, including the sector with no active axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Deformation.Dyadic

namespace PrimeJetPacking

variable {P : Finset ℕ} {n e : ℕ} {B β : ℝ} (pack : PrimeJetPacking P n e B)

/-- Data width of a sector in the packed dyadic list. -/
abbrev dyadicSectorWidth (S : Finset pack.axes) := Fintype.card (∀ i : S, Fin (i.val.val-1))

end PrimeJetPacking

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ExtensionCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simulating a binary linear circuit over a finite free coefficient algebra -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section Ring

variable {K E I O D T : Type*} [CommRing K] [CommRing E] [Algebra K E] [Fintype D]

def liftedInput (b : Module.Basis D K E) (d₀ : D) (x : I → K) (i : I) : E :=
  x i • b d₀

def wireValue (b : Module.Basis D K E) (d₀ : D) {r : ℕ}
    (p : Program E I r) (w : I ⊕ Fin r) (x : I → K) : E :=
  Sum.elim (liftedInput b d₀ x) (p.value (liftedInput b d₀ x)) w

end Ring

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ExtensionProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed scalar multiplication in a power basis

For an ordinary product of degree below twice the modulus degree, the reversed
high coefficients give the quotient via a fixed truncated reciprocal.  This
realizes power-basis reduction using fixed polynomial convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped PowerSeries Classical

noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Reverse the high coefficients, multiply by the fixed reciprocal of the
reversed modulus to precision `e`, and reverse the quotient back. -/
def reciprocalQuotient (e : ℕ) (m y : K[X]) : K[X] :=
  reflect (e - 1) (PowerSeries.trunc e
    (((m.reflect e : K[X]) : K⟦X⟧)⁻¹ * (y.reflect (e + (e - 1)) : K[X])))

/-- The output subtraction is the remainder of the ordinary product by the
fixed minimal polynomial. -/
def fixedProductReduction (e : ℕ) (m s x : K[X]) : K[X] :=
  let y := s * x
  y - m * reciprocalQuotient e m y

open ExactFourier.CoefficientTime

/-- Three fixed lower triangular Toeplitz products, with zero padding and two
reversals. The ordinary product uses precision `2e`; the reciprocal and
quotient corrections each use precision `e`. -/
def fixedScalarCoordinates (e : ℕ) (m s : K[X]) (x : Fin e → K) : Fin e → K :=
  let y := (truncMatrix (2 * e) (s : K⟦X⟧)).mulVec
    (fun j ↦ if h : j.val < e then x ⟨j, h⟩ else 0)
  let reversedHigh := fun i : Fin e ↦ y ⟨e + (e - 1) - i.val, by have := i.isLt; omega⟩
  let qRev := (truncMatrix e ((m.reflect e : K⟦X⟧)⁻¹)).mulVec reversedHigh
  let correction := (truncMatrix e (m : K⟦X⟧)).mulVec (fun j ↦ qRev j.rev)
  fun i ↦ y ⟨i.val, by have := i.isLt; omega⟩ - correction i

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeDigits
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor powers of a fixed prime Fourier kernel

The order is the per-digit radix, and digit positions index the factors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The k-digit tensor power of the unnormalized positive-sign Fourier matrix
with primitive radix-ℓ root ζ. -/
def primeTransform {K : Type*} [CommSemiring K] (ℓ k : ℕ) (ζ : K) :
    Matrix (Fin k → Fin ℓ) (Fin k → Fin ℓ) K :=
  fun i j => ∏ d, ζ ^ ((i d).val * (j d).val)

@[simp] theorem primeTransform_apply {K : Type*} [CommSemiring K] (ℓ k : ℕ) (ζ : K)
    (i j : Fin k → Fin ℓ) : primeTransform ℓ k ζ i j = ∏ d, ζ ^ ((i d).val * (j d).val) :=
  rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FourierSectors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier sectors in a heterogeneous tensor stage

Each factor acts on a disjoint union of active tuples and inactive singletons.
Choosing one part in each factor gives a sector of the full tensor product.
The algorithm runs one prime Fourier tensor circuit on each sector.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {R : Type*} [CommRing R]

/-- One synchronized Fourier stage on a local array. Each block has either
one active digit or zero digits, in which case it is a fixed coordinate. -/
structure PrimeFourierSectors (p : ℕ) (ζ : R) {I : Type} (A : Matrix I I R) where
  B : Type
  [fb : Fintype B]
  [eb : DecidableEq B]
  digits : B → ℕ
  e : (Σ b, Fin (digits b) → Fin p) ≃ I
  block : A.submatrix e e = Matrix.blockDiagonal' (fun b => primeTransform p (digits b) ζ)
  one_digit : ∀ b, digits b ≤ 1

attribute [instance] PrimeFourierSectors.fb PrimeFourierSectors.eb

variable {p : ℕ} {ζ : R} {ι : Type} [Fintype ι] {I : ι → Type}
    {A : ∀ i, Matrix (I i) (I i) R} (D : ∀ i, PrimeFourierSectors p ζ (A i))

abbrev Labels := ∀ i, (D i).B

abbrev Digits (b : Labels D) := Σ i, Fin ((D i).digits (b i))

/-- A point of the full array chooses local sector labels, then one value
for each active digit in their disjoint union. -/
def sectorEquiv_p0 : (Σ b : Labels D, Digits D b → Fin p) ≃ (∀ i, I i) :=
  let assemble : (Σ b : Labels D, ∀ i, Fin ((D i).digits (b i)) → Fin p) ≃
      (∀ i, Σ b, Fin ((D i).digits b) → Fin p) :=
    ⟨fun ⟨b,x⟩ i => ⟨b i, x i⟩, fun y => ⟨fun i => (y i).1, fun i => (y i).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  ((Equiv.sigmaCongrRight fun b : Labels D =>
    Equiv.piCurry (fun i (_ : Fin ((D i).digits (b i))) => Fin p)).trans assemble).trans
      (Equiv.piCongrRight fun i => (D i).e)

def digitTransform (S : Type) [Fintype S] (p : ℕ) (ζ : R) :
    Matrix (S → Fin p) (S → Fin p) R :=
  fun x y => ∏ i, ζ ^ ((x i).val * (y i).val)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GoodGrid
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Good's prime-factor factorization on a finite grid

Pairwise coprime cyclic lengths admit simultaneous CRT indexing. In these indices the
Fourier matrix is the grid tensor at the primitive factor roots. A common layer-word
depth for all factors therefore suffices for the full transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Finset
open scoped Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

omit [DecidableEq ι] in
theorem modEq_gridProduct {x y : ℕ} (hc : Pairwise (Nat.Coprime on n))
    (h : ∀ i, x ≡ y [MOD n i]) : x ≡ y [MOD ∏ i, n i] := by
  rw [← Finset.prod_map_toList]
  apply (Nat.modEq_list_map_prod_iff _).mpr (fun i _ => h i)
  exact (Finset.nodup_toList _).pairwise_of_forall_ne (fun _ _ _ _ hij => hc hij)

/-- The residue coordinates of a cyclic index for any finite family of coprime factors. -/
def goodGridCRT (hn : ∀ i, 0 < n i) (hc : Pairwise (Nat.Coprime on n)) :
    Fin (∏ i, n i) ≃ ∀ i, Fin (n i) :=
  Equiv.ofBijective (fun x i => ⟨x.val % n i, Nat.mod_lt _ (hn i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y he
      apply Fin.ext
      exact (modEq_gridProduct hc (fun i => congrArg Fin.val (congrFun he i))).eq_of_lt_of_lt
        x.isLt y.isLt, by simp [Fintype.card_pi]⟩)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridPartition
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partition of the axes of a geometric grid

With `c = 1/24` the two thresholds have integer forms `N ≤ B^24` and
`B^12 ≤ N`. A full group satisfies both. At most one group falls short
of the first threshold.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {ι : Type*}

/-- Number of register settings on a list of axes. -/
def axisVolume (a : ι → ℕ) (xs : List ι) : ℕ := (xs.map a).prod

@[simp] lemma axisVolume_nil (a : ι → ℕ) : axisVolume a [] = 1 := rfl

@[simp] lemma axisVolume_cons (a : ι → ℕ) (x : ι) (xs : List ι) :
    axisVolume a (x :: xs) = a x * axisVolume a xs := rfl

@[simp] lemma axisVolume_append (a : ι → ℕ) (xs ys : List ι) :
    axisVolume a (xs ++ ys) = axisVolume a xs * axisVolume a ys := by
  simp [axisVolume]

@[simp] lemma axisVolume_flatten (a : ι → ℕ) (gs : List (List ι)) :
    axisVolume a gs.flatten = (gs.map (axisVolume a)).prod := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [ih]

/-- Large axes, full groups of small axes, and the final possibly empty small group. -/
structure GridPartition (a : ι → ℕ) (N : ℕ) (xs : List ι) where
  large : List ι
  full : List (List ι)
  rest : List ι
  covers : (large ++ (rest ++ full.flatten)).Perm xs
  large_spec : ∀ i ∈ large, N < a i ^ 24
  small_spec : ∀ i ∈ rest ++ full.flatten, a i ^ 24 ≤ N
  full_lower : ∀ g ∈ full, N ≤ axisVolume a g ^ 24
  full_upper : ∀ g ∈ full, axisVolume a g ^ 12 ≤ N
  rest_lt : axisVolume a rest ^ 24 < N

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingCapacity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common working order and extension capacity

The least common multiple of the outer working lengths and short radix orders
fits within the number of complementary coordinate settings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset

section

variable {ι : Type*}

/-- Common order of the transforms on the axes and their short radix blocks. -/
def workingOrder (A : Finset ι) (b : ι → ℕ) (D : Finset ℕ) (s : ℕ → ℕ) : ℕ :=
  Nat.lcm (A.lcm b) (D.lcm s)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common extension for the Fourier transforms within one group of axes -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Filter

section

variable (K : Type*) [Field K] {ι : Type*} [Fintype ι]

/-- The long and short working lengths for a group of axes. -/
structure WorkingGroup (a : ι → ℕ) (t : ℕ) where
  axes : ∀ i, WorkingFactors K (a i) t
  shortExponent : ℕ → ℕ
  short_lower : ∀ i, ∀ d ∈ (axes i).factors, 2 * d ≤ fourierRadix K ^ shortExponent d
  short_upper : ∀ i, ∀ d ∈ (axes i).factors, fourierRadix K ^ shortExponent d < 6 * d
  short_min : ∀ i, ∀ d ∈ (axes i).factors, ∀ j < shortExponent d, fourierRadix K ^ j < 2 * d

namespace WorkingGroup

variable {K} {a : ι → ℕ} {t : ℕ} (w : WorkingGroup K a t)

def length (i : ι) : ℕ := ∏ d ∈ (w.axes i).factors, d

def shortFactors : Finset ℕ := univ.biUnion (fun i ↦ (w.axes i).factors)

noncomputable def order : ℕ :=
  workingOrder univ w.length w.shortFactors (fun d ↦ fourierRadix K ^ w.shortExponent d)

end WorkingGroup

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridAssembly
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reassembling the grouped transforms on the original grid of coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open Finset Matrix

variable {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : ι → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  (A : ∀ i, Matrix (P i) (P i) K)

/-- Apply exactly the factors indexed by `S` on the full grid. -/
def partialGrid (S : Finset ι) : Matrix (∀ i, P i) (∀ i, P i) K :=
  gridTensor (fun i ↦ if i ∈ S then A i else 1)

/-- A group transform in parallel for all settings of the complementary coordinates. -/
def fiberGrid (S : Finset ι) :=
  Matrix.blockDiagonal (fun _ : (∀ i : {i // i ∉ S}, P i.val) ↦
    gridTensor (fun i : S ↦ A i.val))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridFactor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The factors of a geometric grid

The geometric-grid theorem allows evaluation at distinct geometric nodes, its inverse,
and either orientation of a triangular Toeplitz matrix with nonzero main diagonal.
These conditions persist when the entries are embedded in a working field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix ExactFourier.CoefficientTime
open scoped Matrix

variable {K E : Type*} [Field K] [Field E] {a : ℕ}

/-- An allowed axis matrix of the geometric-grid theorem. The axis length
condition `2 ≤ a` is imposed on the family of axes. -/
inductive GridFactor : Matrix (Fin a) (Fin a) K → Prop
  | geometric (q : K) (hq : q ≠ 0) (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) :
      GridFactor (geometricMatrix a q)
  | inverseGeometric (q : K) (hq : q ≠ 0) (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) :
      GridFactor (geometricMatrix a q)⁻¹
  | lower (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) : GridFactor (truncMatrix a f)
  | upper (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) : GridFactor (truncMatrix a f)ᵀ

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridUpperStatement
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The uniform geometric grid upper estimate -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

universe v

/-- The geometric-grid theorem. Its constant is chosen before the field, grid
shape and individual matrices. An empty family represents a size-one grid. -/
def UniformGridUpper : Prop :=
  ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type v) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (a : ι → ℕ) (T : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K),
      (∀ i, 2 ≤ a i) → (∀ i, GridFactor (T i)) →
      let N := ∏ i, a i
      (complexity (gridTensor T) : ℝ) ≤ C * N * (1 + Real.logb 2 N) ^ α

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GroupGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The character transform is a product of geometric grids

The finite abelian group structure theorem supplies the cyclic factors. Each
factor order divides the group exponent, so primitive roots for all factors
already lie in the given admissible field. Permuting the two index sets
identifies the character table entrywise with the tensor product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped BigOperators

variable (G K : Type*) [AddCommGroup G] [Fintype G] [Field K]

/-- Data for a cyclic-factor grid, including the row and column bijections
in the coefficient representation of the matrix. -/
structure FourierGrid where
  Axis : Type
  [finiteAxis : Fintype Axis]
  size : Axis → ℕ
  two_le : ∀ i, 2 ≤ size i
  root : Axis → K
  primitive : ∀ i, IsPrimitiveRoot (root i) (size i)
  rows : Character G K ≃ (∀ i, Fin (size i))
  cols : G ≃ (∀ i, Fin (size i))
  reindex_eq : Matrix.reindex rows cols (fourierMatrix G K) =
    gridTensor (fun i => geometricMatrix (size i) (root i))

attribute [instance] FourierGrid.finiteAxis

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedCyclotomicRoots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier roots over protected rationals

The monic cyclotomic quotient contains its tautological primitive root.
Every integer coprime to the protected primes is a unit in the coefficient
extension, including the orders of the Fourier kernels used in the shear.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- The explicit coefficient extension for a protected Fourier kernel. -/
abbrev ProtectedCyclotomic (L : Finset ℕ) (n : ℕ) :=
  AdjoinRoot (cyclotomic n (protectedRationals L))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TensorGrouping
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping bounded tensor factors into pairs

Pairing axes lets a construction on local widths at least four handle
arbitrary widths at least two. One dummy binary axis suffices in odd length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker
noncomputable section

/-- Uniform size estimate for prescribed square factors whose widths lie in
the closed interval from `lo` to `hi`. The constant is independent of the
widths, the number of factors, and their entries. -/
def BoundedGridTensorEstimate (R : Type*) [CommSemiring R] (lo hi : ℕ) (β C : ℝ) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, lo ≤ n i ∧ n i ≤ hi) →
    ∀ A : (i : Fin k) → Matrix (Fin (n i)) (Fin (n i)) R,
      (complexity (gridTensor A) : ℝ) ≤ C * (↑(∏ i, n i) : ℝ) * (1 + (k : ℝ))^β

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralTensorRecovery
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering bounded-width integral tensor circuits

The two coefficient rings need only provide circuits for local matrices in the
image of the integers. The binary constant is uniform over the prime set
selected by clearing the denominators of the ternary circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Bounded-width grid estimate after mapping prescribed integer factors into
the coefficient ring. -/
def IntegerImageGridTensorEstimate (R : Type*) [CommRing R] (lo hi : ℕ) (β C : ℝ) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, lo ≤ n i ∧ n i ≤ hi) →
    ∀ A : (i : Fin k) → Matrix (Fin (n i)) (Fin (n i)) ℤ,
      (complexity (gridTensor (fun i => (A i).map (Int.castRingHom R))) : ℝ) ≤
        C * (↑(∏ i, n i) : ℝ) * (1 + (k : ℝ))^β

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix packing into quadratic coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open scoped Classical

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra S A]
variable {n e r N : ℕ}

/-- Route the operand to its mixed-radix positions in the first scalar coordinate.
Unoccupied positions and the second scalar coordinate use zero readouts. -/
def quadraticPackingCircuit (he : 0 < e) (hr : 0 < r) (hcap : 8*n ≤ e*r*N) :
    Circuit R (Fin n) ((Fin e × Fin r × Fin N) × Fin 2) 0 where
  program := .nil
  output j := if j.2 = 0 then
    if h : ∃ i, packingInputPosition he hr hcap i = j.1 then
      .scaled 1 (.inl h.choose) else .zero
    else .zero

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyTransforms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the multiplication transforms to a protected open list

The transforms start and end in the quadratic coordinates of the three power
bases. Input packing, the split products, and output gathering then give a single
localized open list. The estimates retain the child lengths and all linear costs.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators

variable {R S A U B : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra S A]
variable {e h : B → ℕ} {a d : ℕ}

/-- The two coordinate transforms for multiplication in the packed algebra.
This identity applies to any representatives of the inputs and block products. -/
def RecoversAlgebraProduct (φ : R →+* S) (η : S) (m : B → S[X])
    (basis : Module.Basis U S A)
    (forward : Circuit R (U × Fin 2) (JetBlockInput e h) a)
    (backward : Circuit R (JetBlockOutput e h) (U × Fin 2) d) : Prop :=
  ∀ (v w : A) (x y : U × Fin 2 → R),
    (∀ i, QuadraticDescent.decode φ η x i = basis.repr v i) →
    (∀ i, QuadraticDescent.decode φ η y i = basis.repr w i) →
    ∀ z : JetBlockOutput e h → R,
    (∀ b, jetOutputValueOver φ η (m b) (fun t => z ⟨b,t⟩) =
      jetBlockValue φ η m (forward.eval x) b * jetBlockValue φ η m (forward.eval y) b) →
    ∀ i, QuadraticDescent.decode φ η (backward.eval z) i = basis.repr (v*w) i

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the two local prime-axis constructions to integral open descent -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Real

/-- The local circuit conclusion at two. The order contains the supplied
ternary radices and all nonscalar orbit lengths. -/
def AtTwoPackedCircuits (β C : ℝ) : Prop :=
  ∀ (n B M : ℕ) (P : Finset ℕ) (A : PrimeJetPacking P n M.totient B),
    0 < n → 6 ≤ B → Odd M → (∀ k : ℕ, 3^k ≤ 8*B → 3^k ∣ M) →
    (∀ p ∈ A.axes, p.Prime ∧ p ≤ B ∧ 7 ≤ p ∧ p % 4 = 3 ∧ (p-1)/2 ∣ M) →
    ProtectedPackedList n {2} (3*8*(9*n)) (A.childCutoff 8) (A.widthWork C β (A.childCutoff 8))

/-- The local circuit conclusion for the Gaussian binary kernel. The work
constant precedes the choice of all excluded primes. -/
def DyadicPackedCircuits (F : Type*) [Field F] (β C : ℝ) : Prop :=
  ∀ (η : ℝ) (n B : ℕ) (D : DyadicAxisPacking F η n B),
    0 < n → 6 ≤ B → ∀ L : Finset ℕ,
    (∀ l ∈ L, l.Prime ∧ l ≠ 2 ∧ ¬ l ∣ D.orderTimesVolume) →
    ProtectedPackedList n L (3*6*(9*n)) (D.packing.childCutoff 6)
      (D.packing.widthWork C β (D.packing.childCutoff 6))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAuxiliarySlice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates for a subspace in the auxiliary slice of an axis chart

If a subspace lies in the zero axis slice, projection onto the auxiliary
factor embeds it there. A complement in that factor gives coordinates that
keep both the axis value and the original subspace representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K E A : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup A] [Module K A]

/-- A choice of auxiliary complement together with coordinates respecting the given subspace. -/
structure AuxiliarySlice (e : E ≃ₗ[K] K × A) (H : Submodule K E) where
  C : Submodule K A
  split : (H × C) ≃ₗ[K] A
  split_zero (u : H) : split (u, 0) = (e u).2
  axis_zero (u : H) : (e u).1 = 0

/-- Projecting a subspace of the zero slice to the auxiliary factor loses no coordinates. -/
def auxiliarySlice (e : E ≃ₗ[K] K × A) (H : Submodule K E) (h : ∀ x ∈ H, (e x).1 = 0) :
    AuxiliarySlice e H := Classical.choice <| by
  let f := (LinearMap.snd K K A).comp (e.toLinearMap.comp H.subtype)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact e.injective (Prod.ext ((h x x.2).trans (h y y.2).symm) hxy)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let g := ((LinearEquiv.ofInjective f hf).prodCongr (LinearEquiv.refl K C)).trans
    ((LinearMap.range f).prodEquivOfIsCompl C hC)
  refine ⟨⟨C, g, ?_, fun u => h u u.2⟩⟩
  intro u
  change f u + 0 = (e u).2
  exact add_zero _

namespace AuxiliarySlice

variable {e : E ≃ₗ[K] K × A} {H : Submodule K E} (S : AuxiliarySlice e H)

/-- Coordinates adapted to cosets of the subspace and to the scalar axis. -/
def chart : (H × (K × S.C)) ≃ₗ[K] E :=
  (LinearEquiv.prodAssoc K H K S.C).symm ≪≫ₗ
    ((LinearEquiv.prodComm K H K).prodCongr (LinearEquiv.refl K S.C)) ≪≫ₗ
    (LinearEquiv.prodAssoc K K H S.C) ≪≫ₗ
    ((LinearEquiv.refl K K).prodCongr S.split) ≪≫ₗ e.symm

end AuxiliarySlice
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching active and inactive digits in a tensor-power Fourier transform -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker

/-- Split a digit vector after its first `a` coordinates. -/
def digitSplitEquiv (ℓ a h : ℕ) :
    (Fin (a + h) → Fin ℓ) ≃ (Fin a → Fin ℓ) × (Fin h → Fin ℓ) :=
  (Fin.appendEquiv a h).symm

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimePencilCoefficients
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian binomial coefficients at a primitive root of unity

The coefficient of an ordered monomial in a power of two quantum-commuting
variables obeys the Gaussian Pascal recurrence. A denominator-free identity
gives its vanishing in every interior position of a primitive-order row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Gaussian Pascal recurrence for the ordered monomials in a quantum binomial. -/
def quantumBinom {K : Type*} [Semiring K] (q : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => q ^ (k + 1) * quantumBinom q n (k + 1) + quantumBinom q n k

section Semiring
variable {K : Type*} [Semiring K] (q : K)

@[simp] theorem quantumBinom_zero_right (n : ℕ) : quantumBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem quantumBinom_zero_succ (k : ℕ) : quantumBinom q 0 (k + 1) = 0 := rfl

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeClockShift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weighted clock and shift matrices for simultaneous matrix evaluation

The columns are indexed by tuples of cyclic digits. The term for digit `i`
increments that digit, multiplies by the chosen affine form for its old value,
and applies a clock factor on every earlier digit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Finset Fin.NatCast

noncomputable section

variable {R : Type*} [CommRing R]

/-- A column-sparse matrix which takes the basis vector at `c` to
`w c` times the basis vector at `f c`. -/
def weightedMapMatrix {A : Type*} [DecidableEq A] (f : A → A) (w : A → R) : Matrix A A R :=
  fun x c => if x = f c then w c else 0

variable {b h : ℕ} [NeZero b]

def advanceDigit (i : Fin h) (x : Fin h → Fin b) : Fin h → Fin b :=
  Function.update x i (x i + 1)

def clockPrefix (ξ : R) (i : Fin h) (x : Fin h → Fin b) : R :=
  ∏ k ∈ Iio i, ξ ^ (x k).val

/-- On the tensor product of `h` factors, apply clocks on the first `i`
digits and a weighted cyclic shift on digit `i`. -/
def qClockTerm (ξ : R) (factors : Fin h → Fin b → R) (i : Fin h) :
    Matrix (Fin h → Fin b) (Fin h → Fin b) R :=
  weightedMapMatrix (advanceDigit i) (fun c => clockPrefix ξ i c * factors i (c i))

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCyclotomicExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime-power roots and repair nodes over the coefficient ring

Starting with a primitive prime-th root, adjoining a prime-power root of it
is a monic extension with an explicit power basis. The powers of the new
root stay distinct in every residue field. Their differences are therefore
units, as required for the Vandermonde repair of arbitrary erasure patterns.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- The one-level root adjunction over the base coefficients. -/
abbrev PrimeCyclotomicExtension (ζ : R) (p a : ℕ) :=
  AdjoinRoot (X ^ (p ^ a) - C ζ)

/-- The generator whose `p^a`-th power is the specified base root. -/
noncomputable abbrev primeCyclotomicRoot (ζ : R) (p a : ℕ) : PrimeCyclotomicExtension ζ p a :=
  AdjoinRoot.root _

/-- A basis of exactly `p^a` coefficient components for restriction of scalars. -/
noncomputable def primeCyclotomicBasis [Nontrivial R] (ζ : R) (a : ℕ) :
    Module.Basis (Fin (p ^ a)) R (PrimeCyclotomicExtension ζ p a) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C ζ (pow_ne_zero a (Fact.out : p.Prime).ne_zero))).basis.reindex
    (finCongr (natDegree_X_pow_sub_C (R := R)))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeQuery
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The quadratic query on two Fourier digits

The positive-sign transform uses the phase `ζ^(xX)`. Summing the
quadratic multiplier in both frequencies gives a scaled Fourier matrix
with the input digits exchanged and one diagonal phase on each side.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Kronecker

variable {ℓ : ℕ} [NeZero ℓ]

section Coefficients
variable {K : Type*} [CommRing K] {ζ : K}

/-- Evaluate a phase at a residue, using its least nonnegative representative. -/
def digitPhase (hζ : IsPrimitiveRoot ζ ℓ) : AddChar (ZMod ℓ) K :=
  AddChar.zmodChar ℓ hζ.pow_eq_one

/-- Orthogonality for the chosen root of unity in the coefficient ring. -/
class PrimeSpectrumOrthogonal (hζ : IsPrimitiveRoot ζ ℓ) : Prop where
  sum_eq (b : ZMod ℓ) :
    ∑ z : ZMod ℓ, digitPhase hζ (z * b) = if b = 0 then (ℓ : K) else 0

instance instPrimeSpectrumOrthogonalOfIsDomain [IsDomain K] (hζ : IsPrimitiveRoot ζ ℓ) : PrimeSpectrumOrthogonal hζ where
  sum_eq b := by
    have h := AddChar.sum_mulShift b (AddChar.zmodChar_primitive_of_primitive_root ℓ hζ)
    by_cases hb : b = 0
    · simp [hb, ZMod.card]
    · simpa [digitPhase, hb] using h

end Coefficients

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimePredictor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bounded-degree predictor for the window of digit counts

For fixed shifts of the prime-order queries, a linear combination of their
powers detects each shifted residue. Coefficient extraction from the integral
binomial series then produces the predictor without division by factorials.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open MvPolynomial
variable {ℓ m : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

abbrev QueryPolynomial (ℓ m : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial (Fin m × ZMod ℓ) K

def queryPowerValues (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ) :
    Fin m × ZMod ℓ → K := fun p => digitPhase hζ (p.2 * k p.1)

def residueIndicator (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β u : ZMod ℓ) :
    QueryPolynomial ℓ m K :=
  C (Ring.inverse (ℓ : K)) * ∑ a : ZMod ℓ, C (digitPhase hζ (a * (β-u))) *
    (if a = 0 then 1 else X (j,a))

def countSeries (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β : ZMod ℓ) :
    PowerSeries (QueryPolynomial ℓ m K) :=
  PowerSeries.mk fun d => if d = 0 then 1 else
    ∑ u : ZMod ℓ, C ((u.val.choose d : ℕ) : K) * residueIndicator hζ j β u

/-- The shifted count c in the manuscript, formed using the least residues. -/
def shiftedCount (k β : Fin m → ZMod ℓ) : ℕ := ∑ j, (k j + β j).val

def weightedDegree {σ : Type*} (P : PowerSeries (MvPolynomial σ K)) : Prop :=
  ∀ d, (PowerSeries.coeff d P).totalDegree ≤ d

/-- A polynomial of degree at most D in the nonconstant powers of the m
queries. The integer window start may be negative. -/
def countPredictor (hζ : IsPrimitiveRoot ζ ℓ) (β : Fin m → ZMod ℓ) (u : ℤ) (D : ℕ) :
    QueryPolynomial ℓ m K :=
  C (digitPhase hζ ((u : ZMod ℓ) - ∑ j, β j)) *
    ∑ h ∈ Finset.range (D+1), C ((ζ-1)^h) * PowerSeries.coeff h
      (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) * ∏ j, countSeries hζ j (β j))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowHoeffding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concentration of the shifted digit count

Under independent uniform shifts, the centered least representatives have
range width ℓ − 1. Hoeffding's inequality applied to their sum and its negative
gives a two-sided tail bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

/-- Independent uniform shifts of the radix digits. -/
def uniformShiftMeasure (ℓ m : ℕ) [NeZero ℓ] : Measure (Fin m → ZMod ℓ) :=
  Measure.pi fun _ => uniformOn Set.univ

instance instIsProbabilityMeasureForallFinZModUniformShiftMeasure (ℓ m : ℕ) [NeZero ℓ] : IsProbabilityMeasure (uniformShiftMeasure ℓ m) := by
  unfold uniformShiftMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rounded spectral-repair window -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

/-- The first exponent `r` for which `2^r ≥ 2m`. -/
def repairWindowR (m : ℕ) : ℕ := Nat.clog 2 (2 * m)

/-- The integer radius used for the shifted count. -/
def repairWindowRadius (ℓ m : ℕ) : ℕ :=
  (ℓ - 1) * ⌈Real.sqrt (2 * (m : ℝ) * repairWindowR m)⌉₊

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exceptional shifts in the spectral-repair window

The product of the uniform coordinate laws assigns every full shift the same
weight. Its two-sided Hoeffding estimate therefore bounds the number of
exceptional rows at each frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open MeasureTheory ProbabilityTheory
open scoped Classical

/-- Mean of the shifted digit count. -/
def repairWindowMean (ℓ m : ℕ) : ℝ := (m : ℝ) * ((ℓ : ℝ) - 1) / 2

/-- Lower endpoint `⌊μ - B⌋` of the count window. -/
def repairWindowLower (ℓ m : ℕ) : ℤ := ⌊repairWindowMean ℓ m - repairWindowRadius ℓ m⌋

/-- Upper endpoint `⌈μ + B⌉` of the count window. -/
def repairWindowUpper (ℓ m : ℕ) : ℤ := ⌈repairWindowMean ℓ m + repairWindowRadius ℓ m⌉

/-- The degree allowance for interpolation on all integer counts in the window. -/
def repairWindowDegree (ℓ m : ℕ) : ℕ :=
  (repairWindowUpper ℓ m - repairWindowLower ℓ m).toNat

/-- Shifts for which the predictor's integer count misses its interpolation interval. -/
def exceptionalShifts {ℓ m : ℕ} [NeZero ℓ] (k : Fin m → ZMod ℓ) : Finset (Fin m → ZMod ℓ) :=
  Finset.univ.filter fun β =>
    (shiftedCount k β : ℤ) ∉ Set.Icc (repairWindowLower ℓ m) (repairWindowUpper ℓ m)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowRows
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exceptional rows for repeated copies of each shift

A repair row is indexed by its shift and a repetition number. All copies of
one shift have the same shifted count at a given frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ m : ℕ} [NeZero ℓ]

/-- Exceptional rows among `B` copies of every shift. -/
def exceptionalShiftRows (k : Fin m → ZMod ℓ) (B : ℕ) :
    Finset ((Fin m → ZMod ℓ) × Fin B) :=
  exceptionalShifts k ×ˢ Finset.univ

@[simp] theorem mem_exceptionalShiftRows (k : Fin m → ZMod ℓ) {B : ℕ}
    (r : (Fin m → ZMod ℓ) × Fin B) :
    r ∈ exceptionalShiftRows k B ↔
      (shiftedCount k r.1 : ℤ) ∉ Set.Icc (repairWindowLower ℓ m) (repairWindowUpper ℓ m) := by
  simp [exceptionalShiftRows, exceptionalShifts]

/-- Number the shift-repetition pairs by consecutive indices. -/
def shiftRowEquivFin (ℓ m B : ℕ) [NeZero ℓ] :
    ((Fin m → ZMod ℓ) × Fin B) ≃ Fin (ℓ ^ m * B) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card])

/-- The exceptional set in the consecutive numbering of the repair rows. -/
def exceptionalShiftRowIndices (k : Fin m → ZMod ℓ) (B : ℕ) : Finset (Fin (ℓ ^ m * B)) :=
  (exceptionalShiftRows k B).map (shiftRowEquivFin ℓ m B).toEmbedding

@[simp] theorem mem_exceptionalShiftRowIndices (k : Fin m → ZMod ℓ) {B : ℕ}
    (i : Fin (ℓ ^ m * B)) :
    i ∈ exceptionalShiftRowIndices k B ↔
      (shiftedCount k ((shiftRowEquivFin ℓ m B).symm i).1 : ℤ) ∉
        Set.Icc (repairWindowLower ℓ m) (repairWindowUpper ℓ m) := by
  rw [exceptionalShiftRowIndices, Finset.mem_map_equiv, mem_exceptionalShiftRows]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowPencil
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common-width pencil acting on repair rows

Each shift has a full block of independent input rows. In the spectral basis
the same specialized matrix acts on the block at each step.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix MvPolynomial

variable {ℓ m b h : ℕ} [NeZero ℓ] {K V ν : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {ζ : K}

/-- Pack the shift and the clock digit vector using the row numbering of the repair program. -/
def clockShiftRowEquivFin (ℓ m b h : ℕ) [NeZero ℓ] :
    ((Fin m → ZMod ℓ) × (Fin h → Fin b)) ≃ Fin (ℓ ^ m * b ^ h) :=
  let clock : (Fin h → Fin b) ≃ Fin (b ^ h) := Fintype.equivFinOfCardEq (by simp)
  ((Equiv.refl _).prodCongr clock).trans (shiftRowEquivFin ℓ m (b ^ h))

variable (hζ : IsPrimitiveRoot ζ ℓ) (S : V ≃ₗ[K] (ν → K)) (k : ν → Fin m → ZMod ℓ)
variable (L : (Fin m → ZMod ℓ) →
  Matrix (Fin h → Fin b) (Fin h → Fin b) (MvPolynomial (Fin m × ZMod ℓ) K))

/-- Apply one specialized pencil to each shift block in the spectral basis. -/
def countPencilStep (x : Fin (ℓ ^ m * b ^ h) → V) (i : Fin (ℓ ^ m * b ^ h)) : V :=
  let e := clockShiftRowEquivFin ℓ m b h
  let r := e.symm i
  S.symm fun ω => (((L r.1).map (eval (queryPowerValues hζ (k ω)))) *ᵥ
    fun a => S (x (e (r.1, a))) ω) r.2

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeOrdinaryPencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An ordinary pencil stage on the clock rows

Each coefficient matrix mixes rows inside a shift block. The nonconstant
terms apply powers of the corresponding queries to the resulting rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix MvPolynomial Finset

variable {K V ν : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {ℓ m b h : ℕ} [NeZero ℓ] {ζ : K}

variable (Q : Fin m → Module.End K V)
variable (A₀ : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) K)
variable (A : (Fin m → ZMod ℓ) → Fin m → ZMod ℓ → Matrix (Fin h → Fin b) (Fin h → Fin b) K)

/-- Apply one ordinary stage with constant coefficient matrices and powers of the queries. -/
def queryPencilStage (x : Fin (ℓ ^ m * b ^ h) → V) (i : Fin (ℓ ^ m * b ^ h)) : V :=
  let e := clockShiftRowEquivFin ℓ m b h
  let r := e.symm i
  let mix (B : Matrix (Fin h → Fin b) (Fin h → Fin b) K) := ∑ v, B r.2 v • x (e (r.1, v))
  mix (A₀ r.1) + ∑ j, ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, (Q j ^ a.val) (mix (A r.1 j a))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRepairVandermonde
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Vandermonde checks for bounded-column repair -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Matrix

variable {R : Type*} [CommRing R] {W s j : ℕ}

/-- The parity-check matrix on the nodes `ρ`, using exponents from zero to `s - 1`. -/
def repairCheck (ρ : Fin W → R) (s : ℕ) : Matrix (Fin s) (Fin W) R :=
  fun t u => ρ u ^ t.val

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRepair
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full-rate Hermite repair of a spectral prediction

All computations are at a common frequency. The repair table takes
the two syndromes `H (P X)` and `H X` and returns `a` and `z • a`.
The same pointwise pair of transposed check matrices applies to those outputs.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

/-- The Hermite filter `y - u (y^(ℓ+1) - y)` with `u = 1/ℓ`. -/
def hermiteFilter (ℓ : ℕ) (u : R) : R[X] := X - C u * (X ^ (ℓ+1) - X)

/-- The two input and output blocks of the frequency table each have `s` rows.
The inverse of the restricted checks is `L`; its transpose encodes the correction. -/
def hermiteRepairTable {j s : ℕ} (L : Matrix (Fin j) (Fin s) R) (d : Fin j → R) (z : R) :
    ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)) :=
  let decode := (Lᵀ.mulVecLin).comp <| (diagonal d).mulVecLin.comp <|
    L.mulVecLin.comp (LinearMap.fst R _ _ - z • LinearMap.snd R _ _)
  decode.prod (z • decode)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRepairProgram
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full-rate Hermite repair program in ordinary coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
noncomputable section

variable {R V ν : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A fixed scalar matrix combines rows pointwise. -/
def repairMixRows {m n : ℕ} (H : Matrix (Fin m) (Fin n) R) (x : Fin n → V) (i : Fin m) : V :=
  ∑ j, H i j • x j

/-- One table on two blocks of `s` rows. Each block has one forward and
one inverse conversion per row. -/
def ordinaryRepairTable {s : ℕ} (S : V ≃ₗ[R] (ν → R))
    (T : ν → ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)))
    (v₁ v₂ : Fin s → V) : (Fin s → V) × (Fin s → V) :=
  let outputs := fun ω => T ω (fun i => S (v₁ i) ω, fun i => S (v₂ i) ω)
  (fun i => S.symm (fun ω => (outputs ω).1 i), fun i => S.symm (fun ω => (outputs ω).2 i))

/-- The instruction sequence uses one predictor application for `px`,
`ℓ` additional iterations on `px`, and one application to the correction. -/
def hermiteRepairProgram {W s : ℕ} (ℓ : ℕ) (u : R) (P : (Fin W → V) → (Fin W → V))
    (S : V ≃ₗ[R] (ν → R)) (H : Matrix (Fin s) (Fin W) R)
    (T : ν → ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)))
    (x : Fin W → V) : Fin W → V :=
  let px := P x
  let t := ordinaryRepairTable S T (repairMixRows H px) (repairMixRows H x)
  let Z := repairMixRows Hᵀ t.1
  let FZ := repairMixRows Hᵀ t.2
  fun i => px i - u • ((P^[ℓ] px) i - px i) - P Z i + FZ i

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowRepair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral repair for the shifted-count predictors

The same number of independent rows is allocated to every shift. The concrete
exceptional sets are small enough for the fixed Vandermonde checks. One table
recovers the common product on every row at every frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ m B : ℕ} [NeZero ℓ]

section Ring
variable {R : Type*} [CommRing R] {ζ : R}

/-- The number of check rows sufficient for the uniformly repeated shift batch. -/
def countRepairChecks (ℓ m B : ℕ) : ℕ := (ℓ ^ m * B) / (2 * m ^ 3)

/-- The scalar produced by the count predictor on a numbered row. -/
def countPredictorEigenvalue (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ)
    (i : Fin (ℓ ^ m * B)) : R :=
  MvPolynomial.eval (queryPowerValues hζ k)
    (countPredictor hζ ((shiftRowEquivFin ℓ m B).symm i).1
      (repairWindowLower ℓ m) (repairWindowDegree ℓ m))

/-- The multiplier of the product of all the queries at the indicated frequency. -/
def countQueryProduct (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ) : R :=
  ∏ j, digitPhase hζ (k j)

end Ring

variable {K V ν : Type*} [Field K] [AddCommGroup V] [Module K V] {ζ : K}

/-- The source chooses the least power of the radix at least `max 2 D`. -/
def countPencilOrder (ℓ m : ℕ) : ℕ :=
  ℓ ^ Nat.clog ℓ (max 2 (repairWindowDegree ℓ m))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeFixedWidth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common clock width independent of the coefficient ring

Index clock digits by the entire box of exponent vectors of polynomials of degree
at most `b`. Including unused monomials permits the cycle length, row count and
number of Vandermonde nodes to be chosen before extending the coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open MvPolynomial Matrix

/-- One clock digit for each possible componentwise bounded exponent vector. -/
def primeClockDigits (ℓ m b : ℕ) : ℕ := (b + 1) ^ (m * ℓ)

/-- Number of independent predictor rows in a single label. -/
def primePredictorRows (ℓ m b : ℕ) : ℕ := ℓ ^ m * b ^ primeClockDigits ℓ m b

def boxExponent {σ : Type*} [Fintype σ] (b : ℕ) :
    (σ → Fin (b+1)) ↪ (σ →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  inj' := by
    intro a a' he
    funext i
    exact Fin.ext (DFunLike.congr_fun he i)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeFixedRepair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed repair pencil over a finite free coefficient extension

The common clock width and the pencil coefficients are chosen before the
number of columns of a Fourier row. The check table may depend on the
frequency tuple in each particular row length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix MvPolynomial

variable {K : Type*} [CommRing K] [Nontrivial K] {ℓ m b : ℕ} [NeZero ℓ] [NeZero b] {ζ : K}

/-- Fixed coefficients and a certificate for one ordinary clock stage. -/
structure PrimeRepairPencil (ℓ m b : ℕ) [NeZero ℓ] (hζ : IsPrimitiveRoot ζ ℓ) where
  L : (Fin m → ZMod ℓ) → Matrix (Fin (primeClockDigits ℓ m b) → Fin b)
    (Fin (primeClockDigits ℓ m b) → Fin b) (MvPolynomial (Fin m × ZMod ℓ) K)
  A₀ : (Fin m → ZMod ℓ) → Matrix (Fin (primeClockDigits ℓ m b) → Fin b)
    (Fin (primeClockDigits ℓ m b) → Fin b) K
  A : (Fin m → ZMod ℓ) → Fin m → ZMod ℓ → Matrix (Fin (primeClockDigits ℓ m b) → Fin b)
    (Fin (primeClockDigits ℓ m b) → Fin b) K
  stage : ∀ β k, (L β).map (eval (queryPowerValues hζ k)) = A₀ β + ∑ j,
    ∑ a ∈ Finset.univ.erase (0 : ZMod ℓ), queryPowerValues hζ k (j,a) • A β j a
  power : ∀ β, (L β)^b = countPredictor hζ β (repairWindowLower ℓ m) (repairWindowDegree ℓ m) • 1

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBitLetter
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rectangles for the first differing bit of two letters

An equality cut records the entire letter. A cut at bit `i` records
the common preceding prefix and the source bit; at the destination
the bit is complemented. Thus equality of records is a rectangle condition.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- A letter over the alphabet of size `2^b`. -/
abbrev BitLetter (b : ℕ) := Fin b → Bool

/-- The data stored for an equality cut or a cut at a particular bit. -/
def BitRecord (b : ℕ) : Option (Fin b) → Type
  | none => BitLetter b
  | some i => (Fin i.val → Bool) × Bool

instance instFintypeBitRecord (b : ℕ) (c : Option (Fin b)) : Fintype (BitRecord b c) := by
  cases c <;> dsimp only [BitRecord, BitLetter] <;> infer_instance

instance instDecidableEqBitRecord (b : ℕ) (c : Option (Fin b)) : DecidableEq (BitRecord b c) := by
  cases c <;> dsimp only [BitRecord, BitLetter] <;> infer_instance

/-- The source stores its prefix and its bit at the cut. -/
def leftBitRecord {b : ℕ} (c : Option (Fin b)) (v : BitLetter b) : BitRecord b c :=
  match c with
  | none => v
  | some i => (fun j => v (j.castLE i.isLt.le), v i)

/-- The destination stores its prefix and the complement of its bit at the cut. -/
def rightBitRecord {b : ℕ} (c : Option (Fin b)) (w : BitLetter b) : BitRecord b c :=
  match c with
  | none => w
  | some i => (fun j => w (j.castLE i.isLt.le), !(w i))

/-- The two sides of cut `i` match exactly when `i` is the first differing bit. -/
theorem bitRecord_some_eq_iff {b : ℕ} (v w : BitLetter b) (i : Fin b) :
    leftBitRecord (some i) v = rightBitRecord (some i) w ↔
      (∀ j < i, v j = w j) ∧ v i ≠ w i := by
  change ((fun j : Fin i.val => v (j.castLE i.isLt.le)), v i) =
    ((fun j : Fin i.val => w (j.castLE i.isLt.le)), !(w i)) ↔ _
  rw [Prod.mk.injEq, Bool.eq_not_iff, and_congr_left_iff]
  intro _
  exact ⟨fun h j hj => congrFun h ⟨j.val, hj⟩,
    fun h => funext fun j => h (j.castLE i.isLt.le) j.isLt⟩

/-- Matching cut records come from equal letters precisely for the equality cut. -/
theorem eq_iff_cut_none {b : ℕ} {c : Option (Fin b)} {v w : BitLetter b}
    (h : leftBitRecord c v = rightBitRecord c w) : v = w ↔ c = none := by
  cases c with
  | none => exact iff_of_true h rfl
  | some i =>
    have hne := ((bitRecord_some_eq_iff v w i).mp h).2
    exact iff_of_false (fun he => hne (congrFun he i)) (by simp)

/-- Every ordered pair of letters belongs to exactly one cut. -/
theorem existsUnique_bitCut {b : ℕ} (v w : BitLetter b) :
    ∃! c : Option (Fin b), leftBitRecord c v = rightBitRecord c w := by
  classical
  by_cases hvw : v = w
  · exact ⟨none, hvw, fun c hc => (eq_iff_cut_none hc).mp hvw⟩
  let bad := Finset.univ.filter fun i => v i ≠ w i
  have hbad : bad.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := bad.min' hbad
  have hi : (∀ j < i, v j = w j) ∧ v i ≠ w i := by
    refine ⟨fun j hj => by
      by_contra h
      exact hj.not_ge (bad.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)), ?_⟩
    exact (Finset.mem_filter.mp (bad.min'_mem hbad)).2
  refine ⟨some i, (bitRecord_some_eq_iff v w i).mpr hi, ?_⟩
  rintro (_ | j) hc
  · exact (hvw hc).elim
  · obtain ⟨hpre, hd⟩ := (bitRecord_some_eq_iff v w j).mp hc
    congr 1
    exact le_antisymm (le_of_not_gt fun hij => hi.2 (hpre i hij))
      (le_of_not_gt fun hji => hd (hi.1 j hji))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutingGram
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Hamming Gram matrix for sharing prime-kernel queries

The Gram matrix on q-ary labels detects distances divisible by ℓ. Expanding
the (ℓ−1)-st power by ordered tuples of match indicators gives a feature
space of dimension at most 1 + (1 + L q)^(ℓ−1).
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

abbrev RoutingLabel (L q : ℕ) := Fin L → Fin q

/-- Number of positions at which two labels differ. -/
def routingDistance {L q : ℕ} (v w : RoutingLabel L q) : ℕ :=
  ∑ i, if v i = w i then 0 else 1

/-- The pairing used to test free rectangles in the companion prime kernel. -/
def routingGram (ℓ L q : ℕ) : Matrix (RoutingLabel L q) (RoutingLabel L q) (ZMod ℓ) :=
  fun v w => 1 - (routingDistance v w : ZMod ℓ) ^ (ℓ-1)

theorem routingGram_apply {ℓ L q : ℕ} [Fact ℓ.Prime] (v w : RoutingLabel L q) :
    routingGram ℓ L q v w = if ℓ ∣ routingDistance v w then 1 else 0 := by
  unfold routingGram
  by_cases h : ℓ ∣ routingDistance v w
  · have hz := (ZMod.natCast_eq_zero_iff ..).mpr h
    have hℓ := (Fact.out : ℓ.Prime).one_lt
    simp [h, hz, show ℓ - 1 ≠ 0 by omega]
  · have hz : (routingDistance v w : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    simp [h, ZMod.pow_card_sub_one_eq_one hz]

@[simp] theorem routingGram_self {ℓ L q : ℕ} [Fact ℓ.Prime] (v : RoutingLabel L q) :
    routingGram ℓ L q v v = 1 := by simp [routingGram_apply, routingDistance]

abbrev Match (L q : ℕ) := Unit ⊕ Fin L × Fin q
def feature {ℓ L q : ℕ} (v : RoutingLabel L q) : Match L q → ZMod ℓ
  | .inl _ => 1
  | .inr (i, a) => if v i = a then 1 else 0

def matchWeight (ℓ L q : ℕ) : Match L q → ZMod ℓ
  | .inl _ => L
  | .inr _ => -1

theorem distance_eq_sum {ℓ L q : ℕ} (v w : RoutingLabel L q) :
    (routingDistance v w : ZMod ℓ) = ∑ i, matchWeight ℓ L q i * feature v i * feature w i := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, matchWeight, feature,
    mul_one]
  have terms (i : Fin L) :
      (∑ a : Fin q, (-1 : ZMod ℓ) * (if v i = a then 1 else 0) * (if w i = a then 1 else 0)) =
      if v i = w i then -1 else 0 := by simp [mul_ite, eq_comm]
  simp_rw [terms]
  unfold routingDistance
  push_cast
  rw [show (L : ZMod ℓ) = ∑ _ : Fin L, 1 by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

abbrev GramIndex (ℓ L q : ℕ) := Unit ⊕ (Fin (ℓ-1) → Match L q)

def gramWeight (ℓ L q : ℕ) : GramIndex ℓ L q → ZMod ℓ
  | .inl _ => 1
  | .inr t => -(∏ i, matchWeight ℓ L q (t i))

def gramVector {ℓ L q : ℕ} (v : RoutingLabel L q) : GramIndex ℓ L q → ZMod ℓ
  | .inl _ => 1
  | .inr t => ∏ i, feature v (t i)

theorem gram_eq_feature_sum {ℓ L q : ℕ} (v w : RoutingLabel L q) :
    routingGram ℓ L q v w = ∑ i, gramWeight ℓ L q i * gramVector v i * gramVector w i := by
  rw [routingGram, distance_eq_sum]
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, gramWeight, gramVector,
      mul_one, neg_mul, ← Finset.prod_mul_distrib, Finset.sum_neg_distrib]
  let t (z : Match L q) := matchWeight ℓ L q z * feature v z * feature w z
  have hs := Fintype.prod_sum (fun (_ : Fin (ℓ-1)) z => t z)
  change 1 - (∑ z, t z)^(ℓ-1) = 1 + -(∑ y : Fin (ℓ-1) → Match L q, ∏ i, t (y i))
  rw [← hs]
  simp [sub_eq_add_neg]

/-- A nondegenerate diagonal form with nonzero diagonal weights realizes all
the required Gram entries. Each label has norm one, and labels at a distance
nonzero modulo ℓ are orthogonal. -/
theorem exists_routing_gram_vectors (ℓ L q : ℕ) [Fact ℓ.Prime] :
    ∃ D ≤ 1 + (1 + L*q)^(ℓ-1), ∃ a : Fin D → ZMod ℓ, ∃ d : RoutingLabel L q → Fin D → ZMod ℓ,
      (∀ i, a i ≠ 0) ∧ (∀ v w, ∑ i, a i * d v i * d w i = routingGram ℓ L q v w) ∧
      ∀ x : Fin D → ZMod ℓ, (∀ y : Fin D → ZMod ℓ, ∑ i, a i * x i * y i = 0) → x = 0 := by
  classical
  let w := gramWeight ℓ L q
  let J := {i : GramIndex ℓ L q // w i ≠ 0}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, ?_, fun i => w (e i), fun v i => gramVector v (e i), fun i => (e i).2, ?_, ?_⟩
  · calc
      Fintype.card J ≤ Fintype.card (GramIndex ℓ L q) := Fintype.card_subtype_le _
      _ = _ := by simp [GramIndex, Match]
  · intro v v'
    let f (i : GramIndex ℓ L q) := w i * gramVector v i * gramVector v' i
    have hzero (i : {i : GramIndex ℓ L q // ¬ w i ≠ 0}) : f i.val = 0 := by simp [f, not_ne_iff.mp i.2]
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun i => w i ≠ 0) f
    simp only [hzero, Finset.sum_const_zero, add_zero] at hsum
    exact (e.sum_comp (fun i : J => f i.val)).trans (hsum.trans (gram_eq_feature_sum v v').symm)
  · intro x hx
    funext i
    have h := hx (Pi.single i 1)
    simp [Pi.single_apply, mul_ite] at h
    exact h.resolve_left (e i).2

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBitRectangles
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bit rectangles for the Hamming-distance correction

A cut at one position records either an entire common letter or the two
letters' common prefix and the source bit at their first disagreement.
The records at different positions are chosen independently.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

abbrev BitLabel (L b : ℕ) := Fin L → BitLetter b
abbrev BitCuts (L b : ℕ) := Fin L → Option (Fin b)

/-- Each pattern specifies which letter data to retain at each position. -/
abbrev BitRectangle (L b : ℕ) := (c : BitCuts L b) × (∀ i, BitRecord b (c i))

variable {L b : ℕ}

def bitEndpoint (record : ∀ c : Option (Fin b), BitLetter b → BitRecord b c)
    (R : BitRectangle L b) : Set (BitLabel L b) :=
  {v | ∀ i, R.2 i = record (R.1 i) (v i)}

/-- The source side of the rectangle. -/
def bitSources (R : BitRectangle L b) : Set (BitLabel L b) := bitEndpoint leftBitRecord R

/-- The target side of the rectangle. At a cut the target bit is opposite to the stored bit. -/
def bitTargets (R : BitRectangle L b) : Set (BitLabel L b) := bitEndpoint rightBitRecord R

def bitEndpointEquiv (record : ∀ c : Option (Fin b), BitLetter b → BitRecord b c)
    (v : BitLabel L b) : BitCuts L b ≃ {R : BitRectangle L b // v ∈ bitEndpoint record R} where
  toFun c := ⟨⟨c, fun i => record (c i) (v i)⟩, fun _ => rfl⟩
  invFun R := R.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨c, data⟩, hd⟩
    apply Subtype.ext
    exact congrArg (Sigma.mk c) (funext fun i => (hd i).symm)

/-- The products of the one-letter rectangles partition all ordered pairs of labels. -/
theorem existsUnique_bitRectangle (v w : BitLabel L b) :
    ∃! R : BitRectangle L b, v ∈ bitSources R ∧ w ∈ bitTargets R := by
  classical
  choose c hc using fun i => (existsUnique_bitCut (v i) (w i)).exists
  refine ⟨⟨c, fun i => leftBitRecord (c i) (v i)⟩, ⟨fun _ => rfl, hc⟩, ?_⟩
  rintro ⟨c', data⟩ ⟨hs, ht⟩
  have hcut : c' = c := funext fun i =>
    (existsUnique_bitCut (v i) (w i)).unique ((hs i).symm.trans (ht i)) (hc i)
  subst c'
  exact congrArg (Sigma.mk c) (funext hs)

/-- Index a bit letter by the corresponding alphabet of size `2 ^ b`. -/
def bitLetterIndex (b : ℕ) : BitLetter b ≃ Fin (2 ^ b) :=
  Fintype.equivFinOfCardEq (by simp [BitLetter])

/-- Convert each letter into an index of the Hamming Gram matrix. -/
def bitLabelIndex (L b : ℕ) : BitLabel L b ≃ RoutingLabel L (2 ^ b) :=
  Equiv.piCongrRight fun _ => bitLetterIndex b

/-- The number of positions cutting at a first differing bit. -/
def bitCutDistance (c : BitCuts L b) : ℕ := ∑ i, if c i = none then 0 else 1

/-- Every pair on a rectangle has the same exact Hamming distance. -/
theorem routingDistance_bitRectangle (R : BitRectangle L b) {v w : BitLabel L b}
    (hs : v ∈ bitSources R) (ht : w ∈ bitTargets R) :
    routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w) = bitCutDistance R.1 := by
  apply Finset.sum_congr rfl
  intro i _
  have he := eq_iff_cut_none ((hs i).symm.trans (ht i))
  change (if bitLetterIndex b (v i) = bitLetterIndex b (w i) then 0 else 1) = _
  simp only [Equiv.apply_eq_iff_eq, he]

/-- Every nondivisible cut pattern is a rectangle of mutually orthogonal source/target pairs. -/
theorem routingGram_bitRectangle_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] (R : BitRectangle L b)
    (hd : ¬ ℓ ∣ bitCutDistance R.1) {v w : BitLabel L b}
    (hs : v ∈ bitSources R) (ht : w ∈ bitTargets R) :
    routingGram ℓ L (2 ^ b) (bitLabelIndex L b v) (bitLabelIndex L b w) = 0 := by
  simp only [routingGram_apply, routingDistance_bitRectangle R hs ht, ite_eq_right hd]

/-- Rectangles at distances nonzero modulo `ℓ`, with any coefficient depending
only on distance, sum to the indicated correction matrix entry. -/
theorem sum_freeBitRectangle_weights {A : Type*} [AddCommMonoid A] (weight : ℕ → A)
    (ℓ : ℕ) (v w : BitLabel L b) :
    (∑ R : BitRectangle L b,
      if v ∈ bitSources R ∧ w ∈ bitTargets R ∧ ¬ℓ ∣ bitCutDistance R.1
      then weight (bitCutDistance R.1) else 0) =
    let d := routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w)
    if ℓ ∣ d then 0 else weight d := by
  obtain ⟨R, hR, huniq⟩ := existsUnique_bitRectangle v w
  rw [Finset.sum_eq_single R, routingDistance_bitRectangle R hR.1 hR.2]
  · by_cases hd : ℓ ∣ bitCutDistance R.1 <;> simp [hR.1, hR.2, hd]
  · intro R' _ hne
    apply ite_eq_right
    exact fun h => hne (huniq R' ⟨h.1, h.2.1⟩)
  · simp

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleCharged
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged rectangles on bit labels

A charged rectangle records a common restriction of the source and target labels
on a set of at most `t` positions. At degree `j` the rectangles containing a
pair of labels are indexed by the `j`-subsets of its agreement positions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

/-- Supports of charged rectangles of exactly degree `j`. -/
abbrev ChargedSupport (L j : ℕ) := ↥((Finset.univ : Finset (Fin L)).powersetCard j)

/-- The positions and letters recorded by a charged rectangle. -/
abbrev ChargedRectangle (L b t : ℕ) :=
  (j : Fin (t+1)) × (S : ChargedSupport L j.val) × (↥S.val → BitLetter b)

variable {L b t : ℕ}

/-- Both endpoints of a charged rectangle carry the same restriction. -/
def chargedEndpoint (R : ChargedRectangle L b t) : Set (BitLabel L b) :=
  {v | ∀ i : R.2.1.val, R.2.2 i = v i.val}

def agreePositions (v w : BitLabel L b) : Finset (Fin L) :=
  Finset.univ.filter fun i => v i = w i

theorem card_agreePositions (v w : BitLabel L b) :
    (agreePositions v w).card = L - routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
    (fun i => v i = w i)
  have hd : (Finset.univ.filter fun i => v i ≠ w i).card =
      routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w) := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    change (if v i ≠ w i then 1 else 0) = (if bitLetterIndex b (v i) = bitLetterIndex b (w i) then 0 else 1)
    simp [ite_not]
  rw [hd, Finset.card_univ, Fintype.card_fin] at h
  unfold agreePositions
  omega

theorem sum_charged_data {A : Type*} [AddCommMonoid A]
    (u : A) (j : Fin (t+1)) (S : ChargedSupport L j.val) (v w : BitLabel L b) :
    (∑ a : ↥S.val → BitLetter b, if v ∈ chargedEndpoint (⟨j, S, a⟩ : ChargedRectangle L b t) ∧
      w ∈ chargedEndpoint (⟨j, S, a⟩ : ChargedRectangle L b t) then u else 0) =
    if S.val ⊆ agreePositions v w then u else 0 := by
  classical
  let av (i : S.val) := v i.val
  rw [Finset.sum_eq_single av]
  · have h : (v ∈ chargedEndpoint (⟨j, S, av⟩ : ChargedRectangle L b t) ∧
        w ∈ chargedEndpoint (⟨j, S, av⟩ : ChargedRectangle L b t)) ↔ S.val ⊆ agreePositions v w := by
      constructor
      · intro hp i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.2 ⟨i, hi⟩⟩
      · intro hs
        exact ⟨fun _ => rfl, fun i => (Finset.mem_filter.mp (hs i.property)).2⟩
    simp only [h]
  · intro a _ hne
    exact ite_eq_right fun h => hne (funext h.1)
  · simp

/-- Weighted overlaps are binomial coefficients in the number of agreement positions. -/
theorem sum_chargedRectangle_weights {A : Type*} [Semiring A]
    (u : Fin (t+1) → A) (v w : BitLabel L b) :
    (∑ R : ChargedRectangle L b t,
      if v ∈ chargedEndpoint R ∧ w ∈ chargedEndpoint R then u R.1 else 0) =
    ∑ j : Fin (t+1),
      (((L - routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w)).choose j.val : ℕ) : A) * u j := by
  classical
  simp only [Fintype.sum_sigma, sum_charged_data]
  apply Finset.sum_congr rfl
  intro j _
  let B := (Finset.univ : Finset (Fin L)).powersetCard j.val
  have hfilter : B.filter (· ⊆ agreePositions v w) = (agreePositions v w).powersetCard j.val := by
    ext S
    simp only [B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      and_comm]
  change (∑ S : B, if S.val ⊆ agreePositions v w then u j else 0) = _
  rw [Finset.sum_coe_sort B (fun S => if S ⊆ agreePositions v w then u j else 0),
    ← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_powersetCard,
    card_agreePositions, nsmul_eq_mul]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutingPolynomial
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The charged-rectangle coefficients

On distances h divisible by ℓ the charged rectangles must distinguish h=0
from every other such distance. Choose coefficients in the basis of binomials
in the number of equal positions. Its interpolation matrix at step ℓ is
invertible over every commutative ring in which ℓ is a unit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open Polynomial Matrix

theorem choose_progression_expansion {R : Type*} [CommRing R] (s ℓ r t : ℕ) (hr : r ≤ t) :
    (1 + X : R[X])^(s+ℓ*r) = ∑ d : Fin (t+1), C (r.choose d.val : R) *
      ((1 + X)^s * (((1+X)^ℓ-1)^d.val)) := by
  let Y := ((1+X : R[X])^ℓ-1)
  have hpow := add_pow Y 1 r
  rw [Fin.sum_univ_eq_sum_range (f := fun d : ℕ =>
    C (r.choose d : R) * ((1 + X : R[X])^s * (((1 + X)^ℓ-1)^d)))]
  calc
    _ = (1+X)^s * (Y+1)^r := by rw [pow_add, pow_mul]; simp [Y]
    _ = ∑ d ∈ Finset.range (r+1), C (r.choose d : R) * ((1+X)^s * Y^d) := by
      rw [hpow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp [mul_comm, mul_left_comm]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (by simpa using hi : r < i)]

/-- The coefficient matrix of the binomial basis at arithmetic-progression
arguments is invertible over any coefficient ring where the step is a unit. -/
theorem exists_charged_coefficients (R : Type*) [CommRing R] (s ℓ t : ℕ) (hℓ : IsUnit (ℓ : R)) :
    ∃ w : Fin (t+1) → R, ∀ r ≤ t,
      ∑ j : Fin (t+1), ((s+ℓ*r).choose j.val : R) * w j = if r = t then 1 else 0 := by
  classical
  let Z := (1 + X : R[X])^s
  let Y := (1 + X : R[X])^ℓ - 1
  let Q := Y.divX
  have hy0 : Y.coeff 0 = 0 := by simp [Y, coeff_one_add_X_pow]
  have hY : X * Q = Y := by simpa [Q, hy0] using X_mul_divX_add Y
  have hQ : Q.coeff 0 = (ℓ : R) := by simp [Q, Y, coeff_divX, coeff_one_add_X_pow, Polynomial.coeff_one]
  let B : Matrix (Fin (t+1)) (Fin (t+1)) R := fun i j => (Z * Y^i.val).coeff j.val
  have hB (i j : Fin (t+1)) : B i j = ((Z * Q ^ i.val) * X^i.val).coeff j.val := by
    dsimp only [B]
    rw [← hY, mul_pow]
    congr 1
    ac_rfl
  have htri : B.IsUpperTriangular := by
    intro i j hj
    rw [hB, coeff_mul_X_pow']
    simp [show ¬ i.val ≤ j.val from Nat.not_le.mpr hj]
  have hdiag (i : Fin (t+1)) : B i i = (ℓ:R)^i.val := by
    rw [hB, coeff_mul_X_pow']
    simp only [le_rfl, ite_true, if_true, Nat.sub_self, Polynomial.mul_coeff_zero, Z, coeff_one_add_X_pow,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    change (Polynomial.constantCoeff (R := R)) (Q^i.val) = _
    rw [map_pow]
    exact congrArg (fun x : R => x^i.val) hQ
  have hdet : IsUnit B.det := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp_rw [hdiag]
    exact IsUnit.prod_univ_iff.mpr (fun i => hℓ.pow _)
  let w := B⁻¹ *ᵥ Pi.single (Fin.last t) 1
  have hw : B *ᵥ w = Pi.single (Fin.last t) 1 := by
    rw [show B *ᵥ w = (B * B⁻¹) *ᵥ Pi.single (Fin.last t) 1 from Matrix.mulVec_mulVec ..,
      Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
  refine ⟨w, fun r hr => ?_⟩
  have hcoef (j : Fin (t+1)) : ((s+ℓ*r).choose j.val : R) =
      ∑ d : Fin (t+1), (r.choose d.val : R) * B d j := by
    rw [← coeff_one_add_X_pow, choose_progression_expansion s ℓ r t hr, finsetSum_coeff]
    simp [B, Z, Y]
  simp_rw [hcoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change ∑ i : Fin (t+1), ((r.choose i.val : ℕ) : R) * (B *ᵥ w) i = _
  rw [hw]
  simp [Pi.single_apply, mul_ite, Fin.last]
  by_cases he : r = t
  · simp [he]
  · simp [he, Nat.choose_eq_zero_of_lt (by omega : r < t)]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleWeights
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distance weights of the prime Fourier rectangles

On the multiples of the prime step, binomial interpolation on the number of
matching letters gives the diagonal indicator. On every other distance the
unique free rectangle supplies the negative of this weight.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {L b q : ℕ}

theorem routingDistance_le (v w : RoutingLabel L q) : routingDistance v w ≤ L := by
  calc
    _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum fun i _ => by
      split <;> decide
    _ = _ := by simp

@[simp] theorem routingDistance_eq_zero_iff (v w : RoutingLabel L q) :
    routingDistance v w = 0 ↔ v = w := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    by_contra hne
    simp [hne] at hi
  · rintro rfl
    simp [routingDistance]

/-- The total contribution from weighted common restrictions at Hamming distance `k`. -/
def chargedDistanceWeight {K : Type*} [Semiring K] {t : ℕ}
    (u : Fin (t+1) → K) (L k : ℕ) : K :=
  ∑ j, (((L - k).choose j.val : ℕ) : K) * u j

/-- The binomial weights pick out the diagonal among all distances divisible by `ℓ`. -/
theorem exists_chargedDistanceWeight (K : Type*) [CommRing K] (ℓ L : ℕ)
    (hℓ : 0 < ℓ) (hu : IsUnit (ℓ : K)) :
    ∃ u : Fin (L / ℓ + 1) → K, ∀ k ≤ L, ℓ ∣ k →
      chargedDistanceWeight u L k = if k = 0 then 1 else 0 := by
  obtain ⟨u, hu'⟩ := exists_charged_coefficients K (L % ℓ) ℓ (L / ℓ) hu
  refine ⟨u, fun k hk hd => ?_⟩
  obtain ⟨c, rfl⟩ := hd
  have hc : c ≤ L / ℓ := (Nat.le_div_iff_mul_le hℓ).mpr (by rwa [Nat.mul_comm])
  have hcut : L - ℓ * c = L % ℓ + ℓ * (L / ℓ - c) := by
    rw [Nat.mul_sub]
    have h := Nat.mod_add_div L ℓ
    have hmul := Nat.mul_le_mul_left ℓ hc
    omega
  have heq : L / ℓ - c = L / ℓ ↔ ℓ * c = 0 := by
    rw [Nat.mul_eq_zero]
    omega
  simpa only [chargedDistanceWeight, hcut, heq] using hu' (L / ℓ - c) (Nat.sub_le ..)

/-- A free bit rectangle has a single exact Hamming distance, nonzero modulo `ℓ`. -/
abbrev FreeBitRectangle (ℓ L b : ℕ) := {R : BitRectangle L b // ¬ℓ ∣ bitCutDistance R.1}

/-- Removing rectangles of divisible distance leaves the weighted correction. -/
theorem sum_freeRectangle_weights {K : Type*} [AddCommMonoid K] (weight : ℕ → K)
    (ℓ : ℕ) (v w : BitLabel L b) :
    (∑ R : FreeBitRectangle ℓ L b,
      if v ∈ bitSources R.val ∧ w ∈ bitTargets R.val then weight (bitCutDistance R.val.1) else 0) =
    let d := routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w)
    if ℓ ∣ d then 0 else weight d := by
  rw [← sum_freeBitRectangle_weights weight ℓ v w]
  trans ∑ R ∈ Finset.univ.filter (fun R : BitRectangle L b => ¬ℓ ∣ bitCutDistance R.1),
      if v ∈ bitSources R ∧ w ∈ bitTargets R then weight (bitCutDistance R.1) else 0
  · simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (fun R : BitRectangle L b => if v ∈ bitSources R ∧ w ∈ bitTargets R
        then weight (bitCutDistance R.1) else 0) (p := fun R => ¬ℓ ∣ bitCutDistance R.1)
  · simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro R _
    split_ifs <;> simp_all

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleSystem
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weighted rectangles realizing identity routing in the prime Fourier kernel

Each charged rectangle uses one common restriction on both endpoints. Each free
rectangle uses the first-disagreement partition. Its sources and targets have
zero pairing, so their endpoint Fourier transforms can be shared across queries.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

/-- Weighted identity routing together with the diagonal form on common coordinates. -/
structure PrimeRectangleSystem (K : Type*) [CommRing K] (ℓ L b : ℕ) where
  D : ℕ
  dimension_le : D ≤ 1 + (1 + L * 2^b)^(ℓ-1)
  a : Fin D → ZMod ℓ
  d : BitLabel L b → Fin D → ZMod ℓ
  diagonal_ne_zero : ∀ i, a i ≠ 0
  gram : ∀ v w, ∑ i, a i * d v i * d w i =
    routingGram ℓ L (2^b) (bitLabelIndex L b v) (bitLabelIndex L b w)
  chargedWeight : ChargedRectangle L b (L / ℓ) → K
  freeWeight : FreeBitRectangle ℓ L b → K
  identity : ∀ v w : BitLabel L b,
    (∑ R, if v ∈ chargedEndpoint R ∧ w ∈ chargedEndpoint R then chargedWeight R else 0) +
    (∑ R : FreeBitRectangle ℓ L b, if v ∈ bitSources R.val ∧ w ∈ bitTargets R.val
      then freeWeight R else 0) = if v = w then 1 else 0

/-- Identity routing over any coefficient ring in which the prime step is a unit. -/
theorem exists_primeRectangleSystem (K : Type*) [CommRing K] (ℓ L b : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) : Nonempty (PrimeRectangleSystem K ℓ L b) := by
  obtain ⟨u, hu⟩ := exists_chargedDistanceWeight K ℓ L (Fact.out : ℓ.Prime).pos hℓ
  obtain ⟨D, hD, a, d, ha, hd, _⟩ := exists_routing_gram_vectors ℓ L (2^b)
  refine ⟨{ D := D, dimension_le := hD, a := a, d := fun v => d (bitLabelIndex L b v),
            diagonal_ne_zero := ha, gram := fun v w => hd _ _,
            chargedWeight := fun R => u R.1,
            freeWeight := fun R => -chargedDistanceWeight u L (bitCutDistance R.val.1),
            identity := ?_ }⟩
  intro v w
  rw [sum_chargedRectangle_weights, sum_freeRectangle_weights (fun k => -chargedDistanceWeight u L k)]
  let k := routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w)
  change chargedDistanceWeight u L k + (if ℓ ∣ k then 0 else -chargedDistanceWeight u L k) = _
  have hk : k = 0 ↔ v = w := by simp [k]
  by_cases h : ℓ ∣ k
  · simp only [h, ite_true, if_true, add_zero, hu k (routingDistance_le ..) h, hk]
  · have hne : v ≠ w := fun h' => h ((hk.mpr h').symm ▸ dvd_zero ℓ)
    simp [h, hne]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteOps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit bounds for operators on finite coordinate spaces -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K I J O P : Type*} [CommSemiring K]

/-- A circuit of at most `s` gates implements the operator on every input. -/
def RealizesOp [Fintype I] (F : (I → K) → O → K) (s : ℕ) : Prop :=
  ∃ M : Matrix O I K, RealizableAtMost M s ∧ ∀ x, M.mulVec x = F x

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteLabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent spectral coordinates for each rectangle label -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K L α β ν : Type*} [CommSemiring K]

/-- Apply a linear operator to each label's own coordinates. -/
def primeLabelMap (Q : L → (α → K) →ₗ[K] (β → K)) :
    (L × α → K) →ₗ[K] (L × β → K) where
  toFun x o := Q o.1 (fun a => x (o.1, a)) o.2
  map_add' x y := funext fun ⟨l, b⟩ =>
    congrFun ((Q l).map_add (fun a => x (l, a)) (fun a => y (l, a))) b
  map_smul' c x := funext fun ⟨l, b⟩ =>
    congrFun ((Q l).map_smul c (fun a => x (l, a))) b

/-- Apply the same spectral change of coordinates at every label. -/
def primeLabelSpectralEquiv (L : Type*) (S : (α → K) ≃ₗ[K] (ν → K)) :
    (L × α → K) ≃ₗ[K] (L × ν → K) where
  __ := primeLabelMap (fun _ : L => S.toLinearMap)
  invFun y p := S.symm (fun v => y (p.1, v)) p.2
  left_inv x := funext fun ⟨l, a⟩ => congrFun (S.symm_apply_apply (fun i => x (l, i))) a
  right_inv y := funext fun ⟨l, v⟩ => congrFun (S.apply_symm_apply (fun i => y (l, i))) v

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeQueryTuple
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary kernel of the quadratic multiplier on digit tuples

Each paired coordinate contributes one chirp on each side of a swapped
Fourier transform and a factor of the inverse radix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] {ζ : K}

variable {ι : Type*} [Fintype ι]
open scoped Classical

/-- A phase on a sum of digit exponents factors into coordinate phases. -/
theorem digitPhase_sum (hζ : IsPrimitiveRoot ζ ℓ) (f : ι → ZMod ℓ) :
    digitPhase hζ (∑ i, f i) = ∏ i, digitPhase hζ (f i) := by
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

variable [Invertible (ℓ : K)]

/-- The ordinary kernel of the quadratic frequency multiplier, in paired digit coordinates. -/
noncomputable def primeTupleKernelRing (hζ : IsPrimitiveRoot ζ ℓ) (x y s t : ι → ZMod ℓ) : K :=
  (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
    ∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
      digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i + X i * Z i))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeQueryProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product of the prime-tensor query multipliers -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {ℓ : ℕ} {C J U K : Type*} [Fintype C] [Fintype J] [Fintype U] [CommRing K]

/-- The distinguished digit selected by query `j` and all auxiliary digits
contribute in each column. In the manuscript `C`, `J`, and `U` have
cardinalities `f`, `m`, and `D-1`. -/
def primeQueryExponent (X Z : C → J ⊕ U → ZMod ℓ) (j : J) : ZMod ℓ :=
  ∑ c, (X c (.inl j) * Z c (.inl j) + ∑ i : U, X c (.inr i) * Z c (.inr i))

/-- The multiplier of a query at the pair of digit arrays `(X,Z)`. -/
def primeQueryMultiplier (ψ : AddChar (ZMod ℓ) K) (X Z : C → J ⊕ U → ZMod ℓ) (j : J) : K :=
  ψ (primeQueryExponent X Z j)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeSpectrumEquiv
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier inversion for a pair of digit tuples

The additive character of a primitive root pairs each digit with its corresponding
frequency. Orthogonality on each coordinate gives the normalized negative-sign inverse.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

/-- Two tuples of digits, used for both the ordinary and the frequency indices. -/
abbrev PrimeSpectrumDigits (ι : Type*) (ℓ : ℕ) := (ι → ZMod ℓ) × (ι → ZMod ℓ)

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-- The sum of the two coordinatewise digit pairings. -/
def primeSpectrumPair (x ω : PrimeSpectrumDigits ι ℓ) : ZMod ℓ :=
  ∑ i, (x.1 i * ω.1 i + x.2 i * ω.2 i)

theorem primeSpectrumPair_comm (x ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumPair x ω = primeSpectrumPair ω x := by
  unfold primeSpectrumPair
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x.1 i), mul_comm (x.2 i)]

variable [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

theorem tupleOrthogonality (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (x y : ι → ZMod ℓ) :
    (∑ ω : ι → ZMod ℓ, digitPhase hζ (∑ i, ω i * (x i - y i))) =
      if x = y then (ℓ : K) ^ Fintype.card ι else 0 := by
  simp_rw [digitPhase_sum]
  rw [← Fintype.prod_sum (fun i (z : ZMod ℓ) => digitPhase hζ (z * (x i - y i)))]
  simp_rw [PrimeSpectrumOrthogonal.sum_eq, sub_eq_zero]
  split_ifs with h
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Row orthogonality for the Fourier transform on two digit tuples. -/
theorem primeSpectrum_orthogonality (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (x y : PrimeSpectrumDigits ι ℓ) :
    (∑ ω : PrimeSpectrumDigits ι ℓ, digitPhase hζ (primeSpectrumPair x ω - primeSpectrumPair y ω)) =
      if x = y then (ℓ : K) ^ (2 * Fintype.card ι) else 0 := by
  have phases (ω : PrimeSpectrumDigits ι ℓ) :
      primeSpectrumPair x ω - primeSpectrumPair y ω =
        (∑ i, ω.1 i * (x.1 i - y.1 i)) + ∑ i, ω.2 i * (x.2 i - y.2 i) := by
    rw [primeSpectrumPair, primeSpectrumPair, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [phases, AddChar.map_add_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, tupleOrthogonality]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [Prod.ext_iff, h₁, h₂, two_mul, pow_add]

def spectrumForward (hζ : IsPrimitiveRoot ζ ℓ) :
    (PrimeSpectrumDigits ι ℓ → K) →ₗ[K] (PrimeSpectrumDigits ι ℓ → K) where
  toFun v ω := ∑ x, digitPhase hζ (primeSpectrumPair x ω) * v x
  map_add' v w := by
    ext ω
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext ω
    simp [Finset.mul_sum, mul_left_comm]

variable [Invertible (ℓ : K)]

def spectrumInverse (hζ : IsPrimitiveRoot ζ ℓ)
    (v : PrimeSpectrumDigits ι ℓ → K) (x : PrimeSpectrumDigits ι ℓ) : K :=
  (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
    ∑ ω, digitPhase hζ (-(primeSpectrumPair x ω)) * v ω

theorem spectrum_leftInverse (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    Function.LeftInverse (spectrumInverse (ι := ι) hζ) (spectrumForward hζ) := by
  intro v
  ext x
  change (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
    (∑ ω, digitPhase hζ (-(primeSpectrumPair x ω)) *
      ∑ y, digitPhase hζ (primeSpectrumPair y ω) * v y) = v x
  have inner (ω : PrimeSpectrumDigits ι ℓ) :
      digitPhase hζ (-(primeSpectrumPair x ω)) *
        (∑ y, digitPhase hζ (primeSpectrumPair y ω) * v y) =
      ∑ y, digitPhase hζ (primeSpectrumPair y ω - primeSpectrumPair x ω) * v y := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  simp_rw [inner]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, primeSpectrum_orthogonality, ite_mul, zero_mul]
  simp [← mul_assoc, ← mul_pow]

theorem spectrum_rightInverse (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    Function.RightInverse (spectrumInverse (ι := ι) hζ) (spectrumForward hζ) := by
  intro v
  ext ω
  let c : K := (⅟ (ℓ : K)) ^ (2 * Fintype.card ι)
  change (∑ x, digitPhase hζ (primeSpectrumPair x ω) *
    (c * ∑ ν, digitPhase hζ (-(primeSpectrumPair x ν)) * v ν)) = v ω
  have inner (x : PrimeSpectrumDigits ι ℓ) :
      digitPhase hζ (primeSpectrumPair x ω) *
        (∑ ν, digitPhase hζ (-(primeSpectrumPair x ν)) * v ν) =
      ∑ ν, digitPhase hζ (primeSpectrumPair ω x - primeSpectrumPair ν x) * v ν := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
      primeSpectrumPair_comm x ω, primeSpectrumPair_comm x ν]
  simp_rw [mul_left_comm _ c, inner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, primeSpectrum_orthogonality, ite_mul, zero_mul]
  simp [c, ← mul_assoc, ← mul_pow]

/-- The positive-sign Fourier transform on both digit tuples, with its normalized inverse. -/
def primeSpectrumEquiv (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    (PrimeSpectrumDigits ι ℓ → K) ≃ₗ[K] (PrimeSpectrumDigits ι ℓ → K) :=
  { spectrumForward hζ with
    invFun := spectrumInverse hζ
    left_inv := spectrum_leftInverse hζ
    right_inv := spectrum_rightInverse hζ }

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeSpectrumQueries
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary matrices of diagonal Fourier multipliers on paired tuples

Conjugating a pointwise multiplier by the positive-sign Fourier transform
gives its normalized inversion sum. Query powers and the full dot-product
query use the same conjugating equivalence.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

variable {K ι : Type*} [CommRing K] [Fintype ι] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K}

/-- Apply the frequency-dependent scalar `f` in the Fourier coordinates of a pair of tuples. -/
def primeSpectrumMultiplier (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (f : PrimeSpectrumDigits ι ℓ → K) :
    Module.End K (PrimeSpectrumDigits ι ℓ → K) :=
  let S := primeSpectrumEquiv (ι := ι) hζ
  S.symm.toLinearMap.comp ((LinearMap.mulLeft K f).comp S.toLinearMap)

theorem primeSpectrumMultiplier_apply (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (f v : PrimeSpectrumDigits ι ℓ → K) :
    primeSpectrumMultiplier hζ f v = (primeSpectrumEquiv hζ).symm (f * primeSpectrumEquiv hζ v) := rfl

/-- The query whose phase exponent at the paired frequency `ω` is `k ω`. -/
def primeSpectrumQuery (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ) :
    Module.End K (PrimeSpectrumDigits ι ℓ → K) :=
  primeSpectrumMultiplier hζ (fun ω => digitPhase hζ (k ω))

/-- Multiplication of spectral scalars corresponds to composition in ordinary coordinates. -/
def primeSpectrumMultiplierHom (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    (PrimeSpectrumDigits ι ℓ → K) →* Module.End K (PrimeSpectrumDigits ι ℓ → K) where
  toFun := primeSpectrumMultiplier hζ
  map_one' := by ext v ω; simp [primeSpectrumMultiplier_apply]
  map_mul' f g := by ext v ω; simp [Module.End.mul_apply, primeSpectrumMultiplier_apply, mul_assoc]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBatchParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parameters and ordinary stages of the repaired Fourier batch -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

/-- The two halves of the row, consisting of distinguished and auxiliary digits. -/
abbrev primeRowDigits (ℓ m D f : ℕ) :=
  PrimeSpectrumDigits (Fin f × (Fin m ⊕ Fin (D-1))) ℓ

/-- The per-stage budget: transforms at each free incidence and one common
transform for each charged rectangle and distinguished digit. -/
def primePencilCalls (ℓ L v m D R : ℕ) : ℕ :=
  (2*ℓ*D*R) * (2*(2^v)^L*(1+v)^L + m*(2^L*(2^v)^(L/ℓ)))

variable {K : Type*} [CommRing K] {ℓ m b L v f D : ℕ} [NeZero ℓ] [Invertible (ℓ : K)]
  {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]

/-- Each query acts on its own distinguished digit and all auxiliary digits
independently at every label. -/
def primeBatchQuery (L v m D f : ℕ) (j : Fin m) :
    Module.End K (BitLabel L v × primeRowDigits ℓ m D f → K) :=
  primeLabelMap fun _ => primeSpectrumQuery hζ (fun ω =>
    primeQueryExponent (Function.curry ω.1) (Function.curry ω.2) j)

/-- The ordinary predictor stage on the full label array. -/
def primeConcreteStage (S : PrimeRectangleSystem K ℓ L v)
    (p : PrimeRepairPencil ℓ m b hζ) (f : ℕ) :
    (Fin (primePredictorRows ℓ m b) → BitLabel L v × primeRowDigits ℓ m S.D f → K) →
      (Fin (primePredictorRows ℓ m b) → BitLabel L v × primeRowDigits ℓ m S.D f → K) :=
  queryPencilStage (primeBatchQuery hζ L v m S.D f) p.A₀ p.A

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCoefficientRing
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients for the integral prime Fourier kernel

Adjoining a zero of the prime cyclotomic polynomial to the integers with
the radix inverted gives one coefficient ring for a whole family of
transforms. Its universal property specializes a circuit even to rings
with zero divisors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- Integers with the radix inverted. -/
abbrev PrimeRadixBase (p : ℕ) := Localization.Away (p : ℤ)

/-- The companion's coefficient ring for radix `p`. -/
abbrev PrimeCoefficientRing (p : ℕ) := AdjoinRoot (cyclotomic p (PrimeRadixBase p))

noncomputable abbrev primeCoefficientRoot (p : ℕ) : PrimeCoefficientRing p :=
  AdjoinRoot.root _

noncomputable def radixHom {R : Type*} [CommRing R] {p : ℕ} (hp : IsUnit (p : R)) :
    PrimeRadixBase p →+* R :=
  IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom R) (by simpa using hp)

/-- Specialization is determined by the chosen cyclotomic root. -/
noncomputable def primeCoefficientHom {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (ζ : R) (hp : IsUnit (p : R)) (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) :
    PrimeCoefficientRing p →+* R :=
  AdjoinRoot.lift (radixHom hp) ζ (by
    simpa only [cyclotomic_prime, eval₂_finsetSum, eval₂_pow, eval₂_X] using hsum)

@[simp] theorem primeCoefficientHom_root {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (ζ : R) (hp : IsUnit (p : R)) (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) :
    primeCoefficientHom ζ hp hsum (primeCoefficientRoot p) = ζ :=
  AdjoinRoot.lift_root _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary prime query in common coordinates

Each column carries a pair of vectors in the common space. All coordinates
outside the selected query travel unchanged. Paired changes of basis leave
this kernel invariant, even if the two changes of basis are different.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K}
variable {C V W T : Type*} [Fintype C]
variable [AddCommGroup V] [Module (ZMod ℓ) V] [AddCommGroup W] [Module (ZMod ℓ) W]

/-- Two active vectors in each column and the spectator address. -/
abbrev PrimeCommonAddress (C V T : Type*) := ((C → V) × (C → V)) × T

open scoped Classical in
/-- Ordinary kernel of an invertible query power on a common space of dimension
`D`. The source is the second matrix index and the target is the first. -/
def primeCommonKernel (hζ : IsPrimitiveRoot ζ ℓ)
    (B : V →ₗ[ZMod ℓ] V →ₗ[ZMod ℓ] ZMod ℓ) (a : (ZMod ℓ)ˣ) (D : ℕ) :
    Matrix (PrimeCommonAddress C V T) (PrimeCommonAddress C V T) K :=
  fun o i => if i.2 = o.2 then (⅟(ℓ : K)) ^ (Fintype.card C * D) *
    digitPhase hζ ((↑(a⁻¹) : ZMod ℓ) * ∑ c, B (i.1.1 c - o.1.1 c) (o.1.2 c - i.1.2 c))
    else 0

/-- Change the two active coordinates in every column by the same pair of
maps. The spectator address is retained. -/
def primeCommonChart (p q : V ≃ₗ[ZMod ℓ] W) :
    PrimeCommonAddress C V T ≃ PrimeCommonAddress C W T :=
  ((Equiv.piCongrRight fun _ => p.toEquiv).prodCongr
    (Equiv.piCongrRight fun _ => q.toEquiv)).prodCongr (Equiv.refl T)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonSplit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier inversion of an individual query power

The distinguished slot selected by the query and all its auxiliary slots
carry a quadratic phase. In the remaining slots, character orthogonality
gives the identity kernel.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {C J U : Type*}

/-- The selected distinguished slot and all auxiliary slots in each column. -/
def primeQueryActiveSlot (j : J) : C × (Unit ⊕ U) → C × (J ⊕ U)
  | (c, .inl _) => (c, .inl j)
  | (c, .inr u) => (c, .inr u)

/-- The other distinguished slots in each column. -/
def primeQuerySpectatorSlot (j : J) : C × {j' : J // j' ≠ j} → C × (J ⊕ U)
  | (c, k) => (c, .inl k.val)

open scoped Classical

/-- Partition all slots according to whether query `j` acts on them. -/
def primeQuerySlotEquiv (j : J) :
    (C × (Unit ⊕ U)) ⊕ (C × {j' : J // j' ≠ j}) ≃ C × (J ⊕ U) where
  toFun := Sum.elim (primeQueryActiveSlot j) (primeQuerySpectatorSlot j)
  invFun
    | (c, .inl k) =>
      if h : k = j then .inl (c, .inl ()) else .inr (c, ⟨k, h⟩)
    | (c, .inr u) => .inl (c, .inr u)
  left_inv := by
    rintro (⟨c, _ | u⟩ | ⟨c, k, hk⟩) <;>
      simp [primeQueryActiveSlot, primeQuerySpectatorSlot, *]
  right_inv := by
    rintro ⟨c, k | u⟩
    · by_cases h : k = j <;> simp [h, primeQueryActiveSlot, primeQuerySpectatorSlot]
    · rfl

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Label charts and query coordinates

The same pair of charts is used for a label at every distinguished slot.
The active and spectator slots are separated by permutations; no arithmetic
over the coefficient ring is required.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ : ℕ} {C J U E : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]

/-- Separate the distinguished and auxiliary components in an active vector. -/
def primeCommonLabelComponents :
    (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ) :=
  (LinearEquiv.sumPiEquivProdPi _ _ _ (fun _ => ZMod ℓ)).trans
    ((LinearEquiv.piUnique _ (fun _ : Unit => ZMod ℓ)).prodCongr (LinearEquiv.refl _ _))

/-- A label basis identifies the active local slots with the common space. -/
def primeCommonLabelMap (p : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ)) :
    (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] E := primeCommonLabelComponents.trans p.symm

/-- Both spectator tuples, indexed by the distinguished slots other than `j`. -/
abbrev PrimeCommonSpectators (C : Type*) {J : Type*} (j : J) (ℓ : ℕ) :=
  (C × {k : J // k ≠ j} → ZMod ℓ) × (C × {k : J // k ≠ j} → ZMod ℓ)

/-- Pack both input halves into the active pair of vectors in every column
and the unused addresses. -/
def primeCommonQueryPack (j : J) :
    ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) ≃
      PrimeCommonAddress C (Unit ⊕ U → ZMod ℓ) (PrimeCommonSpectators C j ℓ) :=
  let e := ((primeQuerySlotEquiv j).symm.arrowCongr (Equiv.refl (ZMod ℓ))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.curry _ _ _).prodCongr (Equiv.refl _)))
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

/-- `S_{v,j}` and `T_{v,j}` use the same coordinate permutation on ordinary
inputs and outputs. Only the choice of active slot depends on `j`. -/
def primeCommonQueryChart (j : J) (p q : (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] E) :
    ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) ≃
      PrimeCommonAddress C E (PrimeCommonSpectators C j ℓ) :=
  (primeCommonQueryPack j).trans (primeCommonChart p q)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCostPhase
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the charged common kernel into ordinary Fourier digits

An invertible scalar on the query changes the two chirp phases and permutes
the output digits. All `2 * D` active axes can use the same positive-sign
Fourier transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

abbrev PrimeCommonPair (ℓ f D : ℕ) :=
  (Fin f → Fin D → ZMod ℓ) × (Fin f → Fin D → ZMod ℓ)

def commonPosition (D f : ℕ) :
    Fin f × (Fin D ⊕ Fin D) ≃ Fin ((2 * D) * f) :=
  (Equiv.prodComm _ _).trans
    (((finSumFinEquiv.trans (finCongr (two_mul D).symm)).prodCongr (Equiv.refl _)).trans
      finProdFinEquiv)

def commonDigits {ℓ f D : ℕ} : PrimeCommonPair ℓ f D ≃
    (Fin f × (Fin D ⊕ Fin D) → ZMod ℓ) where
  toFun x p := Sum.elim (x.1 p.1) (x.2 p.1) p.2
  invFun x := (fun c d => x (c, .inl d), fun c d => x (c, .inr d))
  left_inv _ := rfl
  right_inv x := by funext ⟨c,d⟩; cases d <;> rfl

/-- Pack both common tuples into a single Fourier word. -/
def primeCommonPack {ℓ f D : ℕ} [NeZero ℓ] :
    PrimeCommonPair ℓ f D ≃ (Fin ((2*D)*f) → Fin ℓ) :=
  commonDigits.trans ((commonPosition D f).arrowCongr (ZMod.finEquiv ℓ).toEquiv.symm)

/-- Multiplying both halves by a unit and interchanging them is a permutation. -/
def primeCommonSwapScale {ℓ f D : ℕ} (a : (ZMod ℓ)ˣ) :
    PrimeCommonPair ℓ f D ≃ PrimeCommonPair ℓ f D where
  toFun x := (fun c d => a * x.2 c d, fun c d => a * x.1 c d)
  invFun x := (fun c d => ↑(a⁻¹) * x.2 c d, fun c d => ↑(a⁻¹) * x.1 c d)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

variable {ℓ f D : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

/-- The per-row diagonal in the chirped common transform. -/
def primeCommonChirp (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) (x : PrimeCommonPair ℓ f D) : K :=
  digitPhase hζ (∑ c, ∑ d, -(↑(a⁻¹) * x.1 c d * x.2 c d))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite batch reduction for the fixed-prime Fourier kernel

The repair and rectangle routing of the companion paper produce a batch on
`A * f` digits, with `W` independent rows and `σ` calls on a single f-digit
axis. The finite saving is `σ / W < A ^ θ`. Inactive digits provide batches,
and increasing the number reserved for this purpose absorbs the final
partially filled batch.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
open scoped Topology

variable {K : Type*} [CommSemiring K]

/-- The gate budget from the companion paper's finite template. A single
recursive call operates on all radix-ℓ fibers of a row, hence on
`ℓ ^ ((A - 1) * f)` independent inputs of `f` digits. The other linear
operations cost at most `C` times the volume of one work row. -/
def PrimeKernelBatch (ℓ A W σ C : ℕ) (ζ : K) : Prop :=
  ∀ f : ℕ, 0 < f →
    RealizableAtMost (Matrix.blockDiagonal fun _ : Fin W => primeTransform ℓ (A * f) ζ)
      (C * ℓ ^ (A * f) + σ * ℓ ^ ((A - 1) * f) * complexity (primeTransform ℓ f ζ))

noncomputable def paddedKernelConstant (ℓ A W σ C r : ℕ) (θ : ℝ) : ℝ :=
  let small := (ℓ : ℝ) ^ (r + A)
  let b := (σ : ℝ) / W * (1 + (W : ℝ) / (ℓ : ℝ)^r)
  max (1 + small) ((2 * C + small) / ((A : ℝ)^θ - b))

universe u

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compilation of a prime-kernel template

The oracle used by the repair and routing construction is an ordinary circuit
on one `f`-digit axis of a work row. Other live coordinates pass through the
call. This file keeps the local gate count and the number of axis calls
separate until the template is instantiated.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K]

/-- A program with local linear circuits, single-axis Fourier calls,
and serial composition. Each call to an f-digit axis transforms all F fibers
of one work row and preserves an arbitrary finite bank of other registers. -/
inductive PrimeTemplateProgram (ℓ f F : ℕ) (ζ : K) :
    {I O : Type} → Matrix O I K → ℕ → ℕ → Prop where
  | localCircuit {I O : Type} {M : Matrix O I K} {c : ℕ} (h : RealizableAtMost M c) :
      PrimeTemplateProgram ℓ f F ζ M c 0
  | axis (T : Type) [Fintype T] [DecidableEq T] :
      PrimeTemplateProgram ℓ f F ζ (Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin F => primeTransform ℓ f ζ) 0 0 (1 : Matrix T T K)) 0 1
  | serial {I J O : Type} [Fintype J] {M : Matrix O J K} {N : Matrix J I K}
      {c d s t : ℕ} (hM : PrimeTemplateProgram ℓ f F ζ M c s)
      (hN : PrimeTemplateProgram ℓ f F ζ N d t) :
      PrimeTemplateProgram ℓ f F ζ (M * N) (c + d) (s + t)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCostRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free coordinate permutations around a shared query

Every endpoint may use its own chart into the same common coordinates.
The two independent charts place the appropriate entries of a single common
matrix in the block for an ordered source and target pair.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K : Type*} [CommSemiring K] {X Y : Type}

open scoped Classical in
/-- Move a source vector into the coordinates used by the common kernel. -/
def primeCommonGather (e : X ≃ Y) : Matrix Y X K :=
  (1 : Matrix Y Y K).submatrix (Equiv.refl Y) e

open scoped Classical in
/-- Read a common output vector in the coordinates of a target endpoint. -/
def primeCommonScatter (e : X ≃ Y) : Matrix X Y K :=
  (1 : Matrix Y Y K).submatrix e (Equiv.refl Y)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonQuery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Every ordinary query power is the common kernel in label coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {ℓ : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
variable {C J U E : Type*} [Fintype C] [Fintype J] [Fintype U]
variable [AddCommGroup E] [Module (ZMod ℓ) E]

/-- Simultaneous spectral exponent of each query, in the ordinary array's frequencies. -/
def primeCommonQueryExponents (ω : PrimeSpectrumDigits (C × (J ⊕ U)) ℓ) (j : J) : ZMod ℓ :=
  primeQueryExponent (Function.curry ω.1) (Function.curry ω.2) j

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCyclotomicRepair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite coefficient environment of a repaired prime Fourier template

The clock and parity-check nodes are chosen using just the number of queries
and the radix. Their power-basis extension works for every row length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

/-- The extension needs enough prime-power roots for both the clock and all
check nodes. The exponent is fixed before the length of the Fourier axes. -/
noncomputable def primeRepairExtensionExponent (ℓ m : ℕ) : ℕ :=
  max (Nat.clog ℓ (max 2 (repairWindowDegree ℓ m)))
    (Nat.clog ℓ (primePredictorRows ℓ m (countPencilOrder ℓ m)))

variable {R : Type*} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]

/-- The explicit finite free ring used for all lengths of one repair template. -/
abbrev PrimeRepairExtension (ζ : R) (ℓ m : ℕ) :=
  PrimeCyclotomicExtension ζ ℓ (primeRepairExtensionExponent ℓ m)

/-- All coefficient data required by the fixed repair, including its pencil
on independent rows and a full set of admissible Vandermonde nodes. -/
structure PrimeRepairEnvironment (ζ : R) (ℓ m : ℕ) [NeZero ℓ] where
  root : IsPrimitiveRoot (algebraMap R (PrimeRepairExtension ζ ℓ m) ζ) ℓ
  orthogonal : PrimeSpectrumOrthogonal root
  invRadix : PrimeRepairExtension ζ ℓ m
  invRadix_mul : invRadix * ℓ = 1
  pencil : PrimeRepairPencil ℓ m (countPencilOrder ℓ m) root
  nodes : Fin (primePredictorRows ℓ m (countPencilOrder ℓ m)) → PrimeRepairExtension ζ ℓ m
  separated : Pairwise fun i j => IsUnit (nodes i - nodes j)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointAuxiliary
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Auxiliary Fourier endpoints independent of the selected digit

A partial transform along the auxiliary coordinates of both halves acts inside
every distinguished-digit fiber. The chirp on the selected distinguished
coordinates is constant inside that fiber, so it can be applied after the
partial Fourier sum.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The two halves of a digit array, with columns indexed by `C`. -/
abbrev EndpointDigitPairs (C I L : Type*) := (C → I → L) × (C → I → L)

variable {C J U L H R : Type*}

/-- Separate all distinguished coordinates from all auxiliary coordinates. -/
def endpointDigitSplit : EndpointDigitPairs C (J ⊕ U) L ≃
    EndpointDigitPairs C J L × EndpointDigitPairs C U L where
  toFun x := ((fun c j => x.1 c (.inl j), fun c j => x.2 c (.inl j)),
    (fun c u => x.1 c (.inr u), fun c u => x.2 c (.inr u)))
  invFun x := (fun c => Sum.elim (x.1.1 c) (x.2.1 c), fun c => Sum.elim (x.1.2 c) (x.2.2 c))
  left_inv x := by ext c i <;> cases i <;> rfl
  right_inv _ := rfl

/-- The common auxiliary chart keeps every distinguished coordinate intact. -/
def endpointAuxChart (e : EndpointDigitPairs C U L ≃ H × R) :
    EndpointDigitPairs C (J ⊕ U) L ≃ H × (EndpointDigitPairs C J L × R) where
  toFun x := ((e (endpointDigitSplit x).2).1, (endpointDigitSplit x).1,
    (e (endpointDigitSplit x).2).2)
  invFun x := endpointDigitSplit.symm (x.2.1, e.symm (x.1, x.2.2))
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem endpointAuxChart_apply (e : EndpointDigitPairs C U L ≃ H × R)
    (v : EndpointDigitPairs C (J ⊕ U) L) :
    endpointAuxChart e v = ((e (endpointDigitSplit v).2).1, (endpointDigitSplit v).1,
      (e (endpointDigitSplit v).2).2) := rfl

/-- At the selected query, retain its two distinguished column vectors and
place the other distinguished coordinates in a common order. -/
def endpointResidualQueryChart {m : ℕ} (j : Fin (m+1)) :
    EndpointDigitPairs C (Fin (m+1)) L × R ≃
      (((C → L) × (C → L)) × R) × EndpointDigitPairs C (Fin m) L where
  toFun x := (((fun c => x.1.1 c j, fun c => x.1.2 c j), x.2),
    fun c => j.removeNth (x.1.1 c), fun c => j.removeNth (x.1.2 c))
  invFun x := ((fun c => j.insertNth (x.1.1.1 c) (x.2.1 c),
    fun c => j.insertNth (x.1.1.2 c) (x.2.2 c)), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem endpointResidualQueryChart_apply {m : ℕ} (j : Fin (m+1))
    (x : EndpointDigitPairs C (Fin (m+1)) L × R) :
    endpointResidualQueryChart j x =
      (((fun c => x.1.1 c j, fun c => x.1.2 c j), x.2),
        fun c i => x.1.1 c (j.succAbove i), fun c i => x.1.2 c (j.succAbove i)) := rfl

/-- Send the active coordinates to the physical space, leaving the spectator
coordinates in their common order. The two equivalences insert the same
distinguished coordinate and use the two paired bases on the auxiliary digits. -/
def endpointQueryPhysicalChart {m : ℕ} {E : Type*} (j : Fin (m+1))
    (p q : E ≃ L × (U → L)) :
    EndpointDigitPairs C (Fin (m+1) ⊕ U) L ≃
      ((C → E) × (C → E)) × EndpointDigitPairs C (Fin m) L :=
  endpointDigitSplit.trans ((endpointResidualQueryChart j).trans
    { toFun := fun x =>
        ((fun c => p.symm (x.1.1.1 c, x.1.2.1 c), fun c => q.symm (x.1.1.2 c, x.1.2.2 c)), x.2)
      invFun := fun x =>
        (((fun c => (p (x.1.1 c)).1, fun c => (q (x.1.2 c)).1),
          fun c => (p (x.1.1 c)).2, fun c => (q (x.1.2 c)).2), x.2)
      left_inv := by intro; simp
      right_inv := by intro; simp })

@[simp] theorem endpointQueryPhysicalChart_apply {m : ℕ} {E : Type*} (j : Fin (m+1))
    (p q : E ≃ L × (U → L)) (x : EndpointDigitPairs C (Fin (m+1) ⊕ U) L) :
    endpointQueryPhysicalChart j p q x =
      ((fun c => p.symm (x.1 c (.inl j), fun i => x.1 c (.inr i)),
        fun c => q.symm (x.2 c (.inl j), fun i => x.2 c (.inr i))),
        fun c i => x.1 c (.inl (j.succAbove i)), fun c i => x.2 c (.inl (j.succAbove i))) := rfl

section Additive

variable [AddCommGroup L] [AddCommGroup H] [AddCommGroup R]

/-- Extend an additive chart on the paired auxiliary array across all
distinguished digits. Its summation direction is independent of the query. -/
def endpointAuxAddChart (e : H × R ≃+ EndpointDigitPairs C U L) :
    H × (EndpointDigitPairs C J L × R) ≃+ EndpointDigitPairs C (J ⊕ U) L where
  toEquiv := (endpointAuxChart e.symm.toEquiv).symm
  map_add' x y := by
    apply endpointDigitSplit.injective
    apply Prod.ext
    · rfl
    · change e (x.1 + y.1, x.2.2 + y.2.2) = e (x.1, x.2.2) + e (y.1, y.2.2)
      exact map_add e (x.1, x.2.2) (y.1, y.2.2)

/-- Take the auxiliary splitting in each half of each column. The two halves
may use distinct coordinates on their summation and residual subspaces. -/
def endpointAuxPairedAddChart {H₁ H₂ R₁ R₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    [AddCommGroup R₁] [AddCommGroup R₂] (p : H₁ × R₁ ≃+ (U → L)) (q : H₂ × R₂ ≃+ (U → L)) :
    (((C → H₁) × (C → H₂)) × ((C → R₁) × (C → R₂))) ≃+ EndpointDigitPairs C U L where
  toFun x := (fun c => p (x.1.1 c, x.2.1 c), fun c => q (x.1.2 c, x.2.2 c))
  invFun x := ((fun c => (p.symm (x.1 c)).1, fun c => (q.symm (x.2 c)).1),
    fun c => (p.symm (x.1 c)).2, fun c => (q.symm (x.2 c)).2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · funext c
      exact map_add p (x.1.1 c, x.2.1 c) (y.1.1 c, y.2.1 c)
    · funext c
      exact map_add q (x.1.2 c, x.2.2 c) (y.1.2 c, y.2.2 c)

end Additive

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointSplit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two partial transforms on a free rectangle

The source sums over its first coordinate and the transposed destination sums
over its first coordinate. The complementary coordinates on each side encode
the other side's frequency and the common spectator. Thus the intervening map
is a scaled permutation, including when the two sets of representatives differ.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
variable {K H P S T U : Type*} [CommSemiring K]

/-- A partial transform with fixed second coordinate, in coordinates adapted
to its summation subspace. -/
def endpointPartial (F : Matrix H H K) (S : Type*) : Matrix (H × S) (H × S) K :=
  fun o i => if i.2 = o.2 then F o.1 i.1 else 0

/-- Index change between the transformed source and the transposed destination.
The common spectator is preserved and the two frequency coordinates exchange roles. -/
def endpointBridgeEquiv (s : S ≃ P × U) (t : T ≃ H × U) : P × T ≃ H × S where
  toFun o := ((t o.2).1, s.symm (o.1, (t o.2).2))
  invFun i := ((s i.2).1, t.symm (i.1, (s i.2).2))
  left_inv o := by simp
  right_inv i := by simp

/-- Middle map between the endpoints. Its diagonal includes normalization,
representative changes and the phases of the distinguished digits. -/
def endpointBridge (s : S ≃ P × U) (t : T ≃ H × U) (w : P × T → K) :
    Matrix (P × T) (H × S) K :=
  fun o i => if endpointBridgeEquiv s t o = i then w o else 0

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separation of the free-rectangle query kernel

In charts adapted to the input and output summation spaces, the cross phase
splits into two Fourier phases and a phase of the coset representatives.
The input and output chirps on the distinguished digit depend only on those
representatives. They can therefore be included in the intervening monomial.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {ℓ : ℕ} {V C : Type*} [Fintype C] [AddCommGroup V] [Module (ZMod ℓ) V]

/-- Paired first and second halves of a single row at all columns. -/
def endpointSelfPair (B : LinearMap.BilinForm (ZMod ℓ) V) (x : (C → V) × (C → V)) : ZMod ℓ :=
  ∑ c, B (x.1 c) (x.2 c)

/-- The two cross terms of the ordinary quadratic kernel. -/
def endpointCrossPair (B : LinearMap.BilinForm (ZMod ℓ) V) (x z : (C → V) × (C → V)) : ZMod ℓ :=
  ∑ c, (B (x.1 c) (z.2 c) + B (z.1 c) (x.2 c))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointLabel
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full local endpoint of a routing label

The chart used before the partial transform is fixed at the label. Separating
the distinguished digit in its residual changes only the middle permutation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {C J U L H R R₁ R₂ E : Type*}

/-- Read one distinguished coordinate per column, retaining all other columns
and coordinates in the spectator address of the ordinary common query. -/
def endpointDistinguishedSelection (j : J) :
    (C → J → L) ≃ (C → L) × (C × {k : J // k ≠ j} → L) := by
  classical
  exact
    { toFun := fun x => (fun c => x c j, fun v => x v.1 v.2)
      invFun := fun x c k => if h : k = j then x.1 c else x.2 (c, ⟨k,h⟩)
      left_inv := by intro x; funext c k; by_cases hk : k = j <;> simp [hk]
      right_inv := by
        intro x
        apply Prod.ext
        · funext c; simp
        · funext v; simp [v.2.property] }

/-- Split the residual of a local endpoint into active quotient coordinates
and the same spectators used in `primeCommonQueryChart`. -/
def endpointLabelResidual (j : J) :
    EndpointDigitPairs C J L × ((C → R₁) × (C → R₂)) ≃
      ((C → L × R₁) × (C → L × R₂)) ×
      ((C × {k : J // k ≠ j} → L) × (C × {k : J // k ≠ j} → L)) :=
  let e := endpointDistinguishedSelection (C := C) (L := L) j
  { toFun := fun x => ((fun c => ((e x.1.1).1 c, x.2.1 c), fun c => ((e x.1.2).1 c, x.2.2 c)),
      (e x.1.1).2, (e x.1.2).2)
    invFun := fun y => ((e.symm (fun c => (y.1.1 c).1, y.2.1), e.symm (fun c => (y.1.2 c).1, y.2.2)),
      fun c => (y.1.1 c).2, fun c => (y.1.2 c).2)
    left_inv := by intro x; simp
    right_inv := by intro y; simp }

/-- The query paper uses ordinary arrays with uncurried slot addresses. -/
def endpointCurryRows {I : Type*} :
    ((C × I → L) × (C × I → L)) ≃ EndpointDigitPairs C I L :=
  (Equiv.curry C I L).prodCongr (Equiv.curry C I L)

section Label

variable {ℓ : ℕ} [Fact ℓ.Prime] [AddCommGroup E] [Module (ZMod ℓ) E]
variable {p q : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
variable (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H)

/-- The j-independent input array chart along both copies of H in all columns.
For a destination use its perpendicular summation space in place of H. -/
def endpointLabelFiberChart :
    (((C → H) × (C → H)) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) ≃
      ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) :=
  let e := endpointAuxPairedAddChart P.split.toAddEquiv Q.split.toAddEquiv
  (endpointAuxAddChart e).toEquiv.trans endpointCurryRows.symm

variable [Fintype C] [Fintype U]

/-- The auxiliary part of the chirp in local endpoint coordinates. -/
def endpointLabelAuxExponent
    (i : ((C → H) × (C → H)) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) : ZMod ℓ :=
  ∑ c, ∑ u, P.split (i.1.1 c, i.2.2.1 c) u * Q.split (i.1.2 c, i.2.2.2 c) u

/-- The distinguished part of the chirp depends only on the residual. -/
def endpointLabelDistExponent (j : J) (d : EndpointDigitPairs C J (ZMod ℓ)) : ZMod ℓ :=
  ∑ c, d.1 c j * d.2 c j

end Label
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointLabelCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Digit-basis coordinates for the whole label endpoint -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] {C J I U E : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]
variable {p q : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
variable (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) (b : H ≃ₗ[ZMod ℓ] (I → ZMod ℓ))

/-- Pair of H-vectors at each column expressed in ordinary digit coordinates. -/
def endpointLabelBasisRows :
    EndpointDigitPairs C I (ZMod ℓ) ≃ ((C → H) × (C → H)) :=
  let e := Equiv.piCongrRight (fun _ : C => b.symm.toEquiv)
  e.prodCongr e

/-- The full array chart with digit coordinates for the summed vector. -/
def endpointLabelCoordinateChart :
    (EndpointDigitPairs C I (ZMod ℓ) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) ≃
      ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) :=
  ((endpointLabelBasisRows b).prodCongr (Equiv.refl _)).trans (endpointLabelFiberChart P Q)

/-- Using the standard finite basis yields exactly `finrank H` transformed
axes in each half and column. -/
def endpointLabelFinChart [FiniteDimensional (ZMod ℓ) E] :=
  endpointLabelCoordinateChart (C := C) (J := J) P Q (Module.finBasis (ZMod ℓ) H).equivFun

variable [Fintype C] [Fintype U]

/-- The j-independent chirp in the ordinary digit coordinates of the summed
vectors. -/
def endpointLabelCoordinateAux
    (i : EndpointDigitPairs C I (ZMod ℓ) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) : ZMod ℓ :=
  endpointLabelAuxExponent P Q (endpointLabelBasisRows b i.1, i.2)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointGeometry
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paired coordinates at a prime Fourier endpoint

A routing vector of norm one specifies the distinguished axis in both halves
of the array. The remaining axes use a basis of its perpendicular subspace in
the first half and the paired dual basis in the second half.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Split off a normalized vector using its coordinate functional. -/
def normOneSplit (f : E →ₗ[K] K) (d : E) (hd : f d = 1) :
    E ≃ₗ[K] K × LinearMap.ker f where
  toFun x := (f x, ⟨x - f x • d, by simp [LinearMap.mem_ker, hd]⟩)
  invFun u := u.1 • d + (u.2 : E)
  left_inv x := by simp
  right_inv := by
    rintro ⟨c, x⟩
    have hx : f x = 0 := x.property
    apply Prod.ext
    · simp [hd, hx]
    · apply Subtype.ext
      simp [hd, hx]
  map_add' x y := by
    apply Prod.ext
    · exact map_add f _ _
    · apply Subtype.ext
      change x + y - f (x + y) • d = (x - f x • d) + (y - f y • d)
      rw [map_add, add_smul]
      abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul f _ _
    · apply Subtype.ext
      change a • x - f (a • x) • d = a • (x - f x • d)
      rw [map_smul, smul_sub, smul_smul, smul_eq_mul]

variable [FiniteDimensional K E]

/-- Paired charts for the two ordinary halves of a routing label. The
distinguished coordinate is the same functional in both halves, while the
auxiliary axes contribute the usual coordinate dot product to the pairing. -/
theorem exists_primeEndpointLabelCharts (B : LinearMap.BilinForm K E)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (d : E) (hd : B d d = 1) :
    ∃ p q : E ≃ₗ[K] K × (Fin (finrank K E - 1) → K),
      (∀ x, (p x).1 = B d x ∧ (q x).1 = B d x) ∧
      p d = (1, 0) ∧ q d = (1, 0) ∧
      ∀ x y, B x y = (p x).1 * (q y).1 + ∑ i, (p x).2 i * (q y).2 i := by
  classical
  let U := LinearMap.ker (B d)
  let e := normOneSplit (B d) d hd
  have dimU : finrank K U = finrank K E - 1 := by
    have h := e.finrank_eq
    change finrank K E = finrank K (K × U) at h
    rw [Module.finrank_prod, Module.finrank_self] at h
    omega
  have hU : (B.restrict U).Nondegenerate := by
    have h := B.restrict_nondegenerate_orthogonal_spanSingleton hB hs.isRefl
      (show B d d ≠ 0 by rw [hd]; exact one_ne_zero)
    rw [LinearMap.BilinForm.orthogonal_span_singleton_eq_toLin_ker] at h
    exact h
  let b := (Module.finBasis K U).reindex (finCongr dimU)
  let b' := (B.restrict U).dualBasis hU b
  let p := e.trans ((LinearEquiv.refl K K).prodCongr b.equivFun)
  let q := e.trans ((LinearEquiv.refl K K).prodCongr b'.equivFun)
  have hed : e d = (1, 0) := by
    apply Prod.ext
    · exact hd
    · apply Subtype.ext
      change d - B d d • d = 0
      simp [hd]
  refine ⟨p, q, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [p, hed]
  · simp [q, hed]
  · intro x y
    let u := (e x).2
    let v := (e y).2
    have hu : B d u = 0 := u.property
    have hv : B d v = 0 := v.property
    have hx : (e x).1 • d + (u : E) = x := e.symm_apply_apply x
    have hy : (e y).1 • d + (v : E) = y := e.symm_apply_apply y
    have haux : (B.restrict U) u v = ∑ i, b.equivFun u i * b'.equivFun v i := by
      calc
        (B.restrict U) u v = (B.restrict U) v (∑ i, b.repr u i • b i) := by
          rw [b.sum_repr]; exact (hs.restrict U).eq u v
        _ = _ := by
          simp only [map_sum, map_smul, smul_eq_mul, Basis.equivFun_apply,
            b', LinearMap.BilinForm.dualBasis_repr_apply]
    change B x y = (e x).1 * (e y).1 + ∑ i, b.equivFun u i * b'.equivFun v i
    rw [← haux]
    conv_lhs => rw [← hx, ← hy]
    have hud : B u d = 0 := (hs.eq (u : E) d).trans hu
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hd, hud, hv, mul_one, mul_zero, add_zero, zero_add]
    rw [mul_comm]
    rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectanglePairing
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.routingDistance_eq_zero_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite pairing and target spaces for bit rectangles

Each label determines a unit-norm vector. On a rectangle of distance
nonzero modulo the routing prime, all source vectors annihilate the span of
the target vectors. The orthogonal complement of that span is annihilated
by every target vector.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

/-- A finite-dimensional realization of the routing Gram matrix over the prime field. -/
structure BitRoutingGeometry (ℓ L b : ℕ) [Fact ℓ.Prime] where
  D : ℕ
  dim_bound : D ≤ 1 + (1 + L * 2 ^ b) ^ (ℓ - 1)
  form : LinearMap.BilinForm (ZMod ℓ) (Fin D → ZMod ℓ)
  symm : form.IsSymm
  nondegenerate : form.Nondegenerate
  vector : BitLabel L b → Fin D → ZMod ℓ
  pair (v w : BitLabel L b) :
    form (vector v) (vector w) =
      routingGram ℓ L (2 ^ b) (bitLabelIndex L b v) (bitLabelIndex L b w)

namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

@[simp] theorem vector_self (v : BitLabel L b) : G.form (G.vector v) (G.vector v) = 1 := by
  rw [G.pair, routingGram_self]

/-- The subspace generated by the target vectors of a rectangle. -/
def targetSpan (R : BitRectangle L b) : Submodule (ZMod ℓ) (Fin G.D → ZMod ℓ) :=
  Submodule.span (ZMod ℓ) (G.vector '' bitTargets R)

theorem target_mem_targetSpan {R : BitRectangle L b} {w : BitLabel L b} (ht : w ∈ bitTargets R) :
    G.vector w ∈ G.targetSpan R :=
  Submodule.subset_span ⟨w, ht, rfl⟩

/-- Source functionals vanish on the target span for free rectangles. -/
theorem targetSpan_le_sourceKer (R : BitRectangle L b) (hd : ¬ℓ ∣ bitCutDistance R.1)
    {v : BitLabel L b} (hs : v ∈ bitSources R) :
    G.targetSpan R ≤ LinearMap.ker (G.form (G.vector v)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, ht, rfl⟩
  exact (G.pair v w).trans (routingGram_bitRectangle_eq_zero R hd hs ht)

/-- Each target functional vanishes on the orthogonal complement of the target span. -/
theorem orthogonal_targetSpan_le_targetKer (R : BitRectangle L b)
    {w : BitLabel L b} (ht : w ∈ bitTargets R) :
    (G.targetSpan R).orthogonalBilin G.form ≤ LinearMap.ker (G.form (G.vector w)) :=
  fun _ hx => hx _ (G.target_mem_targetSpan ht)

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleGeometry
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local and common coordinates on routing rectangles

Choose the ordinary paired coordinates once per label. For a free rectangle,
each source can sum along the target span inside its auxiliary axes. Each
target can sum along the annihilator inside its own auxiliary axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open Module

section CoordinateSubspace
variable {K E A C : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup A] [Module K A] [AddCommGroup C] [Module K C]
  (e : E ≃ₗ[K] A × C) (H : Submodule K E) (he : ∀ x, x ∈ H ↔ (e x).2 = 0)

/-- Identify an actual subspace with the coordinate block representing it. -/
def endpointAxisEquiv : H ≃ₗ[K] A where
  toFun u := (e u).1
  invFun a := ⟨e.symm (a,0), (he _).mpr (by simp)⟩
  left_inv u := by
    apply Subtype.ext
    apply e.symm_apply_eq.mpr
    exact Prod.ext rfl ((he _).mp u.property).symm
  right_inv a := by simp
  map_add' x y := by simp
  map_smul' a x := by simp

end CoordinateSubspace

namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

abbrev Space := Fin G.D → ZMod ℓ
abbrev AuxSpace := Fin (G.D-1) → ZMod ℓ

/-- Ordinary coordinate maps for the two halves of a label. They use the
same distinguished vector and dual lists of auxiliary axes. -/
structure LabelCharts (v : BitLabel L b) where
  first : G.Space ≃ₗ[ZMod ℓ] ZMod ℓ × G.AuxSpace
  second : G.Space ≃ₗ[ZMod ℓ] ZMod ℓ × G.AuxSpace
  coordinate (x) : (first x).1 = G.form (G.vector v) x ∧ (second x).1 = G.form (G.vector v) x
  first_vector : first (G.vector v) = (1,0)
  second_vector : second (G.vector v) = (1,0)
  pair (x y) : G.form x y = (first x).1 * (second y).1 + ∑ i, (first x).2 i * (second y).2 i

/-- These choices depend on the label alone. -/
def labelCharts (v : BitLabel L b) : G.LabelCharts v := Classical.choice <| by
  have h := exists_primeEndpointLabelCharts G.form G.nondegenerate G.symm (G.vector v)
    (G.vector_self v)
  have hdim : finrank (ZMod ℓ) (Fin G.D → ZMod ℓ) = G.D := by simp
  rw [hdim] at h
  obtain ⟨p,q,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨⟨p,q,h₁,h₂,h₃,h₄⟩⟩

/-- Select the first or the second ordinary half. -/
def halfChart (v : BitLabel L b) (second : Bool) : G.Space ≃ₗ[ZMod ℓ] ZMod ℓ × G.AuxSpace :=
  if second then (G.labelCharts v).second else (G.labelCharts v).first

theorem halfChart_coordinate (v : BitLabel L b) (second : Bool) (x : G.Space) :
    (G.halfChart v second x).1 = G.form (G.vector v) x := by
  cases second
  · exact ((G.labelCharts v).coordinate x).1
  · exact ((G.labelCharts v).coordinate x).2

/-- Local input coset coordinates, with the target span in the auxiliary axes. -/
def sourceSlice (R : BitRectangle L b) (hd : ¬ℓ ∣ bitCutDistance R.1) {v : BitLabel L b}
    (hv : v ∈ bitSources R) (second : Bool) : AuxiliarySlice (G.halfChart v second) (G.targetSpan R) :=
  auxiliarySlice _ _ fun x hx =>
    (G.halfChart_coordinate v second x).trans (G.targetSpan_le_sourceKer R hd hv hx)

/-- Transposed output coset coordinates, with the annihilator in the auxiliary axes. -/
def targetSlice (R : BitRectangle L b) {w : BitLabel L b} (hw : w ∈ bitTargets R)
    (second : Bool) : AuxiliarySlice (G.halfChart w second) ((G.targetSpan R).orthogonalBilin G.form) :=
  auxiliarySlice _ _ fun x hx =>
    (G.halfChart_coordinate w second x).trans (G.orthogonal_targetSpan_le_targetKer R hw hx)

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleCrossCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cross pairing at two local rectangle endpoints

The coordinates summed by the two endpoints use a fixed basis of the target
span and a fixed basis of its annihilator. Each residual indexes a frequency
of the opposite summation space. The remaining pairing involves only the two
coset representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module Matrix

variable {K E A A' : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
  {e : E ≃ₗ[K] K × A} {e' : E ≃ₗ[K] K × A'}

/-- A label slice in the fixed Fourier coordinates of its summation subspace. -/
def AuxiliarySlice.finChart {H : Submodule K E} (X : AuxiliarySlice e H) :
    E ≃ₗ[K] (Fin (finrank K H) → K) × (K × X.C) :=
  X.chart.symm.trans ((finBasis K H).equivFun.prodCongr (LinearEquiv.refl K _))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointColumnPairs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cross frequencies in both halves and all columns of a work row

The first input half pairs with the second output half, and the second input
half with the first output half. Each quotient therefore parametrizes the
opposite half's frequency. The unused distinguished slots pass through both
permutations in the same order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module Matrix

/-- Ordinary coordinates surviving a label's local auxiliary transform. -/
abbrev EndpointLabelResidualIndex (C J L R₁ R₂ : Type*) :=
  EndpointDigitPairs C J L × ((C → R₁) × (C → R₂))

def endpointCrossResidual {C J L R₁ R₂ V : Type*}
    (j : J) (a : L × R₁ ≃ V) (b : L × R₂ ≃ V) :
    EndpointLabelResidualIndex C J L R₁ R₂ ≃
      ((C → V) × (C → V)) × ((C × {k : J // k ≠ j} → L) × (C × {k : J // k ≠ j} → L)) :=
  (endpointLabelResidual j).trans ((((Equiv.piCongrRight (fun _ : C => a)).prodCongr
    (Equiv.piCongrRight (fun _ : C => b))).trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointPairCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cost of the two-half Fourier endpoint

Pairing both halves with their dual coordinates is a Fourier transform on twice
as many axes. Multiplication by the inverse query power relabels the frequencies.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical

variable {ℓ f h F : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

/-- Fourier matrix of the restricted pairing, with character frequencies expressed
in the dual coordinates of both halves. -/
def endpointPairFourier (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) :
    Matrix (PrimeCommonPair ℓ f h) (PrimeCommonPair ℓ f h) K :=
  fun q x => digitPhase hζ (↑(a⁻¹) *
    ∑ c, ∑ i, (x.1 c i * q.1 c i + x.2 c i * q.2 c i))

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointPrograms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared endpoint programs on the physical row

Both endpoint transforms use the auxiliary spaces fixed at their label. The
auxiliary chirp is attached to the ordinary side of each transform, so each
program is independent of the selected distinguished digit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
set_option synthInstance.maxSize 512

variable {ℓ f : ℕ} [Fact ℓ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]
  [FiniteDimensional (ZMod ℓ) E] {J U : Type} [Fintype J] [Fintype U]
  {p q : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
  {K : Type*} [CommRing K] {ζ : K}

abbrev Residual (J : Type) (f : ℕ) (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) :=
  EndpointDigitPairs (Fin f) J (ZMod ℓ) × ((Fin f → P.C) × (Fin f → Q.C))

def auxPhase (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H)
    (i : PrimeCommonPair ℓ f (Module.finrank (ZMod ℓ) H) × Residual J f P Q) : K :=
  digitPhase hζ (-↑(a⁻¹) * endpointLabelCoordinateAux P Q (Module.finBasis (ZMod ℓ) H).equivFun i)

/-- The initial endpoint, with its physical-to-chart permutation and input chirp. -/
def primeSourceEndpoint (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C] :=
  let e := endpointLabelFinChart (C := Fin f) (J := J) P Q
  Matrix.reindex e e (endpointPartial (endpointPairFourier (f := f) (h := Module.finrank (ZMod ℓ) H) hζ a) (Residual J f P Q) *
    Matrix.diagonal (auxPhase (f := f) (J := J) hζ a P Q))

/-- The final endpoint, with the auxiliary chirp on the output coordinates. -/
def primeTargetEndpoint (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C] :=
  let e := endpointLabelFinChart (C := Fin f) (J := J) P Q
  Matrix.reindex e e (Matrix.diagonal (auxPhase (f := f) (J := J) hζ a P Q) *
    endpointPartial (endpointPairFourier (f := f) (h := Module.finrank (ZMod ℓ) H) hζ a) (Residual J f P Q))

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeFourierSectors_FourierSectorGenerators
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier sectors for elementary tensor factors

An identity coordinate is a zero-digit sector. A padded Fourier transform has
one extra sector carrying a single digit, together with the identity sectors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeFourierSectors

variable {R : Type*} [CommRing R]

/-- Decompose an identity matrix into singleton Fourier blocks. -/
def one (p : ℕ) (ζ : R) (I : Type) [Fintype I] [DecidableEq I] :
    PrimeFourierSectors p ζ (1 : Matrix I I R) where
  B := I
  digits := fun _ => 0
  e := {
    toFun := fun ⟨b, _⟩ => b
    invFun := fun b => ⟨b, Fin.elim0⟩
    left_inv := fun ⟨b, x⟩ => congrArg (Sigma.mk b) (Subsingleton.elim _ _)
    right_inv := fun _ => rfl }
  block := by
    ext ⟨a, x⟩ ⟨b, y⟩
    by_cases h : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      simp
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      simp [h]
  one_digit := fun _ => Nat.zero_le _

def paddedDigits {J : Type} : Option J → ℕ
  | none => 1
  | some _ => 0

def paddedEquiv (p : ℕ) (J : Type) :
    (Σ b : Option J, Fin (paddedDigits b) → Fin p) ≃ (Fin p ⊕ J) where
  toFun
    | ⟨none, x⟩ => Sum.inl (x (0 : Fin 1))
    | ⟨some j, _⟩ => Sum.inr j
  invFun
    | Sum.inl x => ⟨none, fun _ => x⟩
    | Sum.inr j => ⟨some j, Fin.elim0⟩
  left_inv := by
    rintro ⟨_ | j, x⟩
    · apply congrArg (Sigma.mk none)
      funext i
      exact congrArg x (Subsingleton.elim (0 : Fin 1) i)
    · apply congrArg (Sigma.mk (some j))
      exact funext fun i => Fin.elim0 i
  right_inv := by rintro (x | j) <;> rfl

/-- Transport all sectors by the same relabeling of input and output wires. -/
def reindex {p : ℕ} {ζ : R} {I J : Type} {A : Matrix I I R}
    (h : PrimeFourierSectors p ζ A) (e : I ≃ J) :
    PrimeFourierSectors p ζ (Matrix.reindex e e A) where
  B := h.B
  digits := h.digits
  e := h.e.trans e
  block := by
    ext i j
    simpa using congrFun (congrFun h.block i) j
  one_digit := h.one_digit

/-- An entire radix-`p` Fourier matrix is one active digit. -/
def full (p : ℕ) (ζ : R) : PrimeFourierSectors p ζ (dftMatrix p ζ) where
  B := Unit
  digits := fun _ => 1
  e := {
    toFun := fun t => t.2 0
    invFun := fun i => ⟨(), fun _ => i⟩
    left_inv := by
      rintro ⟨⟨⟩, x⟩
      apply congrArg (Sigma.mk ())
      exact funext fun i => congrArg x (Subsingleton.elim (0 : Fin 1) i)
    right_inv := fun _ => rfl }
  block := by
    ext ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩
    rw [Matrix.blockDiagonal'_apply_eq]
    change ζ ^ ((x 0).val * (y 0).val) = primeTransform p 1 ζ x y
    simp [primeTransform]
  one_digit := fun _ => le_rfl

end PrimeFourierSectors

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeFourierSectors_FourierSectorPadding
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a Fourier-sector decomposition by idle coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeFourierSectors

variable {R : Type*} [CommRing R] {p : ℕ} {ζ : R} {I : Type} {A : Matrix I I R}

/-- Adjoin identity wires to a matrix with a sector decomposition. Each new
wire is a separate zero-digit sector. -/
def addIdentity (h : PrimeFourierSectors p ζ A) (J : Type) [Fintype J] [DecidableEq J] :
    PrimeFourierSectors p ζ (Matrix.fromBlocks A 0 0 (1 : Matrix J J R)) where
  B := h.B ⊕ J
  digits := Sum.elim h.digits (fun _ => 0)
  e := (Equiv.sumSigmaDistrib (fun b => Fin (Sum.elim h.digits (fun _ : J => 0) b) → Fin p)).trans
    (Equiv.sumCongr h.e (one p ζ J).e)
  block := by
    ext ⟨a, x⟩ ⟨b, y⟩
    cases a <;> cases b
    case inl.inl a b =>
      by_cases h' : a = b
      · subst b
        rw [Matrix.blockDiagonal'_apply_eq]
        change Fin (h.digits a) → Fin p at x y
        exact (congrFun₂ h.block ⟨a, x⟩ ⟨a, y⟩).trans (Matrix.blockDiagonal'_apply_eq ..)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (mt Sum.inl.inj h')]
        change Fin (h.digits a) → Fin p at x
        change Fin (h.digits b) → Fin p at y
        exact (congrFun₂ h.block ⟨a, x⟩ ⟨b, y⟩).trans (Matrix.blockDiagonal'_apply_ne _ _ _ h')
    case inl.inr a b =>
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Sum.inl_ne_inr)]
      rfl
    case inr.inl a b =>
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Sum.inr_ne_inl)]
      rfl
    case inr.inr a b =>
      change (1 : Matrix J J R) a b = _
      by_cases h' : a = b
      · subst b
        rw [Matrix.blockDiagonal'_apply_eq]
        change (1 : Matrix J J R) a a = primeTransform p 0 ζ x y
        simp [primeTransform]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (mt Sum.inr.inj h')]
        simp [h']
  one_digit := by rintro (b | j); exacts [h.one_digit b, Nat.zero_le _]

end PrimeFourierSectors

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteRows
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serial and parallel circuits on ordinary work rows -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K α : Type*} [CommSemiring K] [Fintype α]
  {I J O I' O' : Type*} [Fintype I] [Fintype J] [Fintype I']

/-- Row-indexed notation for a circuit on the wires `I × α`. -/
def RealizesRows (F : (I → α → K) → O → α → K) (c : ℕ) : Prop :=
  RealizesOp (fun x (p : O × α) => F (Function.curry x) p.1 p.2) c

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary circuit cost of the full-rate Hermite repair

The first predictor output is retained across both branches. The check rows
undergo one spectral conversion in each direction. All the remaining mixing
acts independently at each ordinary coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section
open Matrix

variable {K α ν : Type*} [CommRing K] [Fintype α] [Fintype ν]

/-- Work per ordinary coordinate from the two check mixes, two transpose
mixes, the spectral table and the final pointwise linear combination. -/
def hermiteLocalCost (W s : ℕ) : ℕ := 4 * W * s + (2*s)^2 + 4 * W^2

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeJetPacking_AtTwoPackedAxes
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual two-local axes of a prime jet packing

The primes in the packing simultaneously specify its CRT address, the
two-orbit transforms, and the total number of split products. All products
use the same long height, including the sector with no active axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeJetPacking

open Deformation
open scoped BigOperators Classical

variable {P : Finset ℕ} {n B M : ℕ} (A : PrimeJetPacking P n M.totient B)

/-- One output of the transformed two-local product, identified by its active
prime subset and a quadratic and binomial coordinate on each active axis. -/
abbrev AtTwoPoint := Σ S : Finset A.axes, (i : S) → Fin 2 × Fin ((i.val.val - 1)/2)

/-- Facts and coefficient data for the selected axes entering the CRT
packing and prime-grid Fourier circuits. -/
structure AtTwoPackedAxes (hM : Odd M) where
  [prime : ∀ i : A.axes, Fact i.val.Prime]
  mod4 : ∀ i : A.axes, i.val % 4 = 3
  seven_le : ∀ i : A.axes, 7 ≤ i.val
  half_le : ∀ i : A.axes, (i.val-1)/2 ≤ B
  axis : ∀ i : A.axes, AtTwoPrimeAxis M i.val hM (mod4 i) (seven_le i)
  coprime : Pairwise (Function.onFun Nat.Coprime (fun i : A.axes => i.val))
  volume_pos : 0 < ∏ i : A.axes, i.val
  volume_le : (∏ i : A.axes, i.val) ≤ n
  capacity : 8*n ≤ M.totient*A.jet*(∏ i : A.axes, i.val)
  jet_pos : 0 < A.jet
  count_le : Fintype.card A.axes ≤ A.jet
  long_height : 0 < 2*A.jet+2*Fintype.card A.axes ∧
    2*A.jet+2*Fintype.card A.axes ≤ 4*A.jet

/-- Instantiate the coefficient-ring prime-axis presentations from the
divisibilities of the half-predecessors, with their sizes in the actual
packing. -/
noncomputable def atTwoPackedAxes (hM : Odd M)
    (h : ∀ p ∈ A.axes, p.Prime ∧ p ≤ B ∧ 7 ≤ p ∧ p % 4 = 3 ∧ (p-1)/2 ∣ M) :
    A.AtTwoPackedAxes hM := by
  letI : ∀ i : A.axes, Fact i.val.Prime := fun i => ⟨(h i.val i.property).1⟩
  let hmod (i : A.axes) := (h i.val i.property).2.2.2.1
  let h7 (i : A.axes) := (h i.val i.property).2.2.1
  have hd : Fintype.card A.axes ≤ A.jet := by
    rw [Fintype.card_coe]
    exact_mod_cast A.axes_le.trans A.jet_lower
  have hB : 7 ≤ B := by
    obtain ⟨p,hp⟩ := A.axes_nonempty
    exact (h7 ⟨p,hp⟩).trans (h p hp).2.1
  have hj : B ≤ A.jet := by exact_mod_cast A.jet_lower
  refine ⟨hmod, h7, fun i => ?_,
    fun i => atTwoPrimeAxis hM (hmod i) (h7 i) (h i.val i.property).2.2.2.2,
    fun i j hij => (Nat.coprime_primes (Fact.out (p := i.val.Prime))
      (Fact.out (p := j.val.Prime))).mpr (fun he => hij (Subtype.ext he)),
    Finset.prod_pos (fun i _ => (h i.val i.property).1.pos), ?_, ?_, by omega, hd, by omega⟩
  · exact (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans (h i.val i.property).2.1)
  · exact (Finset.prod_coe_sort A.axes id).le.trans A.product_le
  · rw [show (∏ i : A.axes, i.val) = ∏ p ∈ A.axes, p from Finset.prod_coe_sort A.axes id]
    simpa only [mul_rotate] using A.volume_lower

end PrimeJetPacking

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RingTernaryWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ternary Fourier words over a protected coefficient ring

Each monomial layer is an invertible scaled permutation. Both monomial and
Fourier layers count towards the length, which also bounds the number of
Fourier calls after any specialization to a field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

/-- The positive-sign width-three Fourier matrix over a commutative ring. -/
def ringTernaryDFT (ζ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => ζ ^ (i.val * j.val)

/-- Exact width-three word with the total number of slots. -/
inductive RingTernaryWord (ζ : R) : ℕ → Matrix (Fin 3) (Fin 3) R → Prop
  | id : RingTernaryWord ζ 0 1
  | monomial (p : Equiv.Perm (Fin 3)) (c : Fin 3 → Rˣ) :
      RingTernaryWord ζ 1 (fun i j => if p i = j then (c i : R) else 0)
  | fourier : RingTernaryWord ζ 1 (ringTernaryDFT ζ)
  | mul {m n : ℕ} {A B : Matrix (Fin 3) (Fin 3) R} :
      RingTernaryWord ζ m A → RingTernaryWord ζ n B → RingTernaryWord ζ (m+n) (A*B)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TernaryCycleFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three-cycle and its inverse as ternary Fourier words

With the forward cycle sending coordinate zero to coordinate one, Fourier
transformation diagonalizes `I + aP` with eigenvalues `1+a`, `1+aζ` and
`1+aζ²`. Each is a unit whenever their product `1+a³` is a unit. Both
matrix words use two forward Fourier slots and two unit monomial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R]

/-- The identity plus `a` times the forward three-cycle. -/
def ternaryCycleSum (a : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, a; a, 1, 0; 0, a, 1]

/-- The signed adjugate formula, where `t` is the inverse of `1+a³`. -/
def ternaryCycleInv (a t : R) : Matrix (Fin 3) (Fin 3) R :=
  !![t, a^2*t, -a*t; -a*t, t, a^2*t; a^2*t, -a*t, t]

def eigenvalues (ζ a : R) : Fin 3 → R := ![1+a, 1+a*ζ, 1+a*ζ^2]

/-- Reversing the frequency indices and multiplying by the inverse of three
turns a forward ternary transform into its inverse. -/
def reverseScale (t : R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => if Equiv.swap (1 : Fin 3) 2 i = j then t else 0

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TernaryShearIsolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A unit shear on three coordinates

Changing one entry of a weighted cycle, then multiplying by the inverse of
the original cycle, changes only the first row. Two diagonal conjugates
cancel the spectator coefficient and leave a unit coefficient on port one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {ζ : R}

abbrev unitDiag (d : Fin 3 → Rˣ) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal fun i => (d i : R)

/-- The changed edge closes the cycle with weight `a⁴ = (a²)³/a²`. -/
def changedCycle (a : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, a^4; a, 1, 0; 0, a, 1]

def rowUpdate (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, x, y; 0, 1, 0; 0, 0, 1]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleSpecialize
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of the prime routing system

All label directions, rectangle sets, and weights may be fixed over ℤ[1/ℓ]
before choosing the arithmetic field. Base change acts on scalar weights.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

namespace PrimeRectangleSystem

/-- Apply a coefficient homomorphism to the two families of rectangle weights. -/
def map {K E : Type*} [CommRing K] [CommRing E] {ℓ L b : ℕ}
    (S : PrimeRectangleSystem K ℓ L b) (f : K →+* E) : PrimeRectangleSystem E ℓ L b where
  D := S.D
  dimension_le := S.dimension_le
  a := S.a
  d := S.d
  diagonal_ne_zero := S.diagonal_ne_zero
  gram := S.gram
  chargedWeight := fun R => f (S.chargedWeight R)
  freeWeight := fun R => f (S.freeWeight R)
  identity v w := by
    simpa only [map_add, map_sum, apply_ite f, map_zero, map_one] using
      congrArg f (S.identity v w)

/-- A single choice of rectangle data over ℤ[1/ℓ]. -/
def integral (ℓ L b : ℕ) [Fact ℓ.Prime] : PrimeRectangleSystem (Localization.Away (ℓ : ℤ)) ℓ L b :=
  (exists_primeRectangleSystem _ ℓ L b (by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ))).some

/-- Specialization of the same integral routing to every ring with invertible ℓ. -/
def specialize (K : Type*) [CommRing K] (ℓ L b : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    PrimeRectangleSystem K ℓ L b :=
  (integral ℓ L b).map (Localization.awayLift (Int.castRingHom K) (ℓ : ℤ) (by simpa using hℓ))

end PrimeRectangleSystem
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeStrictSaving
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing finite parameters for the prime tensor kernel

The label length is fixed before fixing the alphabet. With alphabet size
`q = 2^b`, take `m = ℓ * q^(L - L/ℓ) + 1`. This guarantees the required
congruence and bounds the charged-rectangle cost per label. Choosing
`L` to be an even multiple of `ℓ` makes the square-root exponent integral.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
open scoped Topology

/-- Number of axis calls allocated to a full repair on `R` rows per label.
There are two endpoint incidence lists for the free rectangles, and one
common transform for each charged rectangle and query. -/
noncomputable def primeKernelCallBudget (ℓ L b m D R : ℕ) : ℕ :=
  let q := 2^b
  let N := q^L
  let stages := (ℓ+2) * countPencilOrder ℓ m
  stages * (2*ℓ*D*R) * (2*N*(1+b)^L + m*(2^L*q^(L/ℓ))) +
    4 * (R/(2*m^3)) * (2*(m+D-1)) * N

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeKernelUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform recursion and coefficient descent for the prime Fourier kernel

The digit count varies after fixing the label set, the repair pencil, and the
finite free extension. The strict saving counts calls relative to all rows
of this fixed batch. Restricting scalars after the recurrence introduces a
single factor depending on the extension degree.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

universe u

/-- The finite batch required of the rectangle and repair construction over a
fixed coefficient ring. The linear local work constant is chosen before the
digit count in `PrimeKernelBatch`. -/
def PrimeRepairedBatches (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K : Type u) [CommRing K] [Nontrivial K] [Invertible (ℓ : K)] (L b m : ℕ)
    (S : PrimeRectangleSystem K ℓ L b) (ζ : K) (hζ : IsPrimitiveRoot ζ ℓ)
    [PrimeSpectrumOrthogonal hζ]
    (_ : PrimeRepairPencil ℓ m (countPencilOrder ℓ m) hζ)
    (ρ : Fin (primePredictorRows ℓ m (countPencilOrder ℓ m)) → K),
    (Pairwise fun i j => IsUnit (ρ i - ρ j)) → 2 ≤ m → m ≡ 1 [MOD ℓ] →
    let R := primePredictorRows ℓ m (countPencilOrder ℓ m)
    ∃ C : ℕ, PrimeKernelBatch ℓ (2*(m+S.D-1)) ((2^b)^L * R)
      (primeKernelCallBudget ℓ L b m S.D R) C ζ

/-- A common constant for every specialization of the prime cyclotomic
coefficient ring, including those into rings with zero divisors. -/
def UniformPrimeKernelBound (ℓ : ℕ) (θ : ℝ) : Prop :=
  ∃ B > (0 : ℝ), ∀ (R : Type u) [CommRing R], IsUnit (ℓ : R) → ∀ ζ : R,
    (∑ i ∈ Finset.range ℓ, ζ^i = 0) → ∀ k : ℕ,
      (complexity (primeTransform ℓ k ζ) : ℝ) ≤ B * (ℓ : ℝ)^k * (1 + (k : ℝ))^θ

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleTransfer
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-coordinate transfers between ordinary query arrays -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- The ordinary coordinates of a paired row in the pencil. -/
abbrev RowAddress (m f : ℕ) := PrimeSpectrumDigits (Fin f × (Fin m ⊕ Fin (G.D-1))) ℓ

/-- Number of independent fibers in each recursive axis call on this row. -/
abbrev axisFibers (m f : ℕ) := ℓ ^ ((2 * (m + G.D - 1) - 1) * f)

/-- Move the ordinary active slots and spectators into common coordinates. -/
def queryChart {m : ℕ} (f : ℕ) (j : Fin m) (v : BitLabel L b) :=
  primeCommonQueryChart (C := Fin f) j
    (primeCommonLabelMap (G.labelCharts v).first) (primeCommonLabelMap (G.labelCharts v).second)

/-- Common kernel in the target and source label charts, including transfers between labels. -/
def transfer {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) {m : ℕ} (f : ℕ) (a : (ZMod ℓ)ˣ) (j : Fin m)
    (w v : BitLabel L b) : Matrix (G.RowAddress m f) (G.RowAddress m f) K :=
  (primeCommonKernel (C := Fin f) (T := PrimeCommonSpectators (Fin f) j ℓ) hζ G.form a G.D).submatrix
    (G.queryChart f j w) (G.queryChart f j v)

end BitRoutingGeometry

/-- Use the routing system's diagonal Gram realization in the endpoint charts. -/
def PrimeRectangleSystem.geometry {K : Type*} [CommRing K] {ℓ L b : ℕ} [Fact ℓ.Prime]
    (S : PrimeRectangleSystem K ℓ L b) : BitRoutingGeometry ℓ L b := by
  let B := Matrix.toBilin' (Matrix.diagonal S.a)
  have eval (x y : Fin S.D → ZMod ℓ) : B x y = ∑ i, S.a i * x i * y i := by
    simp [B, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal, mul_assoc, mul_left_comm]
  have symm : B.IsSymm := ⟨fun x y => by simp [eval, mul_right_comm]⟩
  have sep : B.SeparatingLeft := by
    intro x hx
    funext i
    have h := hx (Pi.single i 1)
    simp [eval, Pi.single_apply, mul_ite] at h
    exact h.resolve_left (S.diagonal_ne_zero i)
  exact ⟨S.D, S.dimension_le, B, symm,
    ⟨sep, fun y hy => sep y fun x => (symm.eq y x).trans (hy x)⟩, S.d,
    fun v w => (eval _ _).trans (S.gram v w)⟩

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleEndpointFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free-rectangle factorization in the physical row coordinates

Fix a free rectangle and a nonzero query power. Each label uses a pair of
auxiliary slices, independent of the selected query. Every transfer across
the rectangle factors between these fixed endpoint transforms through a
scaled permutation of the single physical row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
set_option synthInstance.maxSize 2048
section
open Module
open scoped Classical

variable {ℓ f : ℕ} [Fact ℓ.Prime] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
variable {E : Type} [AddCommGroup E] [Module (ZMod ℓ) E] [FiniteDimensional (ZMod ℓ) E]
variable {U J : Type} [Fintype J] [Fintype U]

def endpointPairDot {n : ℕ} (x y : PrimeCommonPair ℓ f n) : ZMod ℓ :=
  ∑ c, ∑ k, (x.1 c k * y.1 c k + x.2 c k * y.2 c k)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedConstant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The routed pencil in Hermite row coordinates

The constant term mixes only clock rows. Adding the weighted query terms
gives the ordinary pencil stage on the work space whose coordinate is a
label together with a digit array.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical
open Matrix

variable {K : Type*} [CommSemiring K]
variable {L W X A J : Type}

/-- At every label and every digit array entry, apply the same clock-row matrix. -/
def routedConstantMatrix (B : Matrix W W K) : Matrix ((L × W) × X) ((L × W) × X) K :=
  of fun o i => if o.1.1 = i.1.1 then (if o.2 = i.2 then B o.1.2 i.1.2 else 0) else 0

/-- The full routed pencil. The rectangle corrections cancel all terms
linking distinct labels. -/
def routedPencilMatrix [Fintype A] [Fintype J] (B₀ : Matrix W W K)
    (B : A → J → Matrix W W K) (Q : A → J → Matrix X X K) :
    Matrix ((L × W) × X) ((L × W) × X) K :=
  of fun o i => if o.1.1 = i.1.1 then
    (if o.2 = i.2 then B₀ o.1.2 i.1.2 else 0) +
      ∑ a, ∑ j, B a j o.1.2 i.1.2 * Q a j o.2 i.2 else 0

/-- Exchange the label and work-row indices to obtain the row convention
used in the Hermite repair. -/
def routedRowEquiv (L W X : Type) : (L × W) × X ≃ W × (L × X) :=
  ((Equiv.prodComm L W).prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc W L X)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectanglePencilAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Action of the routed pencil on independent clock rows

Embed each shift's coefficient matrix into the clock-row bank. After
rectangle cancellation every label carries a separate copy of each query
power. Their weighted sum is precisely the ordinary pencil stage.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped Classical

variable {ℓ m b h : ℕ} {K : Type*} [CommRing K]

/-- Place each coefficient matrix on the block with its own clock shift. -/
def routedClockMatrix [NeZero ℓ]
    (A : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) K) :
    Matrix (Fin (ℓ^m * b^h)) (Fin (ℓ^m * b^h)) K :=
  let e := clockShiftRowEquivFin ℓ m b h
  fun u v =>
    let i := e.symm u
    let j := e.symm v
    if i.1 = j.1 then A i.1 i.2 j.2 else 0

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedPadding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a rectangle circuit to the complete row bank

Restricting the input wires to a rectangle uses a free readout. A second
readout scales its outputs by the rectangle weight and fills all other
destinations with zero. Both preserve the local and Fourier call counts.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}

/-- The local register indexed by its incident label, row, and array coordinate. -/
abbrev RectangleRegister {L : Type} (S : Set L) (W X : Type) := ((↥S × W) × X)

/-- Forget the proof that a register belongs to a rectangle. -/
def rectangleRegisterVal {L W X : Type} {S : Set L}
    (k : RectangleRegister S W X) : (L × W) × X := ((k.1.1.val, k.1.2), k.2)

/-- Zero outside the rectangle, and the given block times its weight inside. -/
def routedRectangleMatrix {L W X : Type} (S T : Set L) (z : K)
    (B : Matrix ((L × W) × X) ((L × W) × X) K) :
    Matrix ((L × W) × X) ((L × W) × X) K :=
  fun o i => if i.1.1 ∈ S ∧ o.1.1 ∈ T then z * B o i else 0

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedCancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cancellation of off-label transfers in the routed pencil

For fixed source and destination, all incident rectangles carry the same
cross-label operator. Their weights therefore multiply that operator by
the corresponding entry of the identity. Summation over the queries can
take place inside a free rectangle.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

variable {K : Type*} [CommSemiring K] {L W X C U J : Type}

abbrev RoutedRegister (L W X : Type) := ((L × W) × X)

/-- Keep the diagonal label blocks of a transfer on the full row bank. -/
def routedLabelDiagonal (M : Matrix (RoutedRegister L W X) (RoutedRegister L W X) K) :
    Matrix (RoutedRegister L W X) (RoutedRegister L W X) K :=
  fun o i => if i.1.1 = o.1.1 then M o i else 0

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplateProgram_PrimeRoutedBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent prime-kernel programs on a finite family of rectangular blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeTemplateProgram

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}

def splitLast (B X : Type) : X × Option B ≃ X ⊕ (X × B) where
  toFun
    | (x, none) => .inl x
    | (x, some b) => .inr (x, b)
  invFun
    | .inl x => (x, none)
    | .inr (x,b) => (x, some b)
  left_inv := by rintro ⟨x, _ | b⟩ <;> rfl
  right_inv := by rintro (x | ⟨x,b⟩) <;> rfl

end PrimeTemplateProgram

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedCharged
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering and scattering one charged rectangle

Source rows are first pulled to a common coordinate system, combined there, and
transformed once per work row. Target rows read the common outputs through
their own local coordinate changes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {K : Type*} [CommSemiring K]

/-- The block from a source row to a target row of one charged rectangle. -/
def chargedRectangleMatrix {S T W X Y : Type} [Fintype Y] (B : Matrix W W K)
    (post : T → Matrix X Y K) (M : Matrix Y Y K) (pre : S → Matrix Y X K) :
    Matrix ((T × W) × X) ((S × W) × X) K :=
  Matrix.of fun o i => B o.1.2 i.1.2 * (post o.1.1 * M * pre i.1.1) o.2 i.2

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sharing endpoint transforms in a free routing rectangle

All source rows are converted once, followed by the local middle operators,
then all target rows are converted once. The local circuit bound is uniform
in the number of coordinates per row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [CommSemiring K]

/-- Insert one operator between two selected rows, with zero blocks elsewhere. -/
def singleRowBlock {I O X : Type} (o : O) (i : I) (M : Matrix X X K) :
    Matrix (O × X) (I × X) K :=
  of fun u v => if u.1 = o ∧ v.1 = i then M u.2 v.2 else 0

/-- Matrix sent by one rectangle. The endpoint transforms depend only on their
own label and are shared across all middle terms and opposite endpoints. -/
def freeRectangleMatrix {S T W J X : Type} [Fintype J] [Fintype X]
    (B : J → Matrix W W K) (Eout : T → Matrix X X K) (Mid : J → T → S → Matrix X X K)
    (Ein : S → Matrix X X K) : Matrix ((T × W) × X) ((S × W) × X) K :=
  of fun u v => ∑ j, B j u.1.2 v.1.2 * (Eout u.1.1 * Mid j u.1.1 v.1.1 * Ein v.1.1) u.2 v.2


/-- Flatten a matrix of equal-size blocks, placing the row label first. -/
def rowBlocks {I O X : Type} (M : O → I → Matrix X X K) :
    Matrix (O × X) (I × X) K := of fun u v => M u.1 v.1 u.2 v.2

/-- An independent family of operators on the rows in row-first order. -/
def independentRows {I X : Type} (M : I → Matrix X X K) :
    Matrix (I × X) (I × X) K :=
  of fun u v => if u.1 = v.1 then M u.1 u.2 v.2 else 0

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedPieces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rectangle programs on the full routing-label bank

The coefficient matrix acts on the clock rows. Each pair of labels supplies
a coordinate transfer. A rectangle factorization needs to agree with these
transfers only on its own source and target labels.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix Finset
open scoped Classical

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}
variable {L W J X : Type} [Fintype L] [Fintype W] [Fintype X]

/-- One term in a routed pencil, with the target label first in the transfer kernel. -/
def routedPencilTerm (B : Matrix W W K) (H : L → L → Matrix X X K) :
    Matrix ((L × W) × X) ((L × W) × X) K :=
  of fun o i => B o.1.2 i.1.2 * H o.1.1 i.1.1 o.2 i.2

/-- Uniform coefficient of the local gate count for one charged rectangle. -/
def chargedRectangleOverhead (nS nT nW cPre cPost cMid : ℕ) : ℕ :=
  nW * (nS * cPre + nT * cPost + nS * nW + cMid)

/-- Uniform coefficient of the local gate count for one free rectangle. -/
def freeRectangleOverhead (nS nT nW nJ cPre cPost cMid : ℕ) : ℕ :=
  nW * (nT * cPost + nS * cPre) + (nT*nW) * (nS*nW) * nJ * (cMid + nT*nW)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform linear local work across varying digit lengths -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K]

/-- Programs on fixed row banks with local work linear in the varying length of a row.
The gate constant and the call bound are common to all positive digit lengths. -/
def LinearRowTemplate (ℓ : ℕ) (F : ℕ → ℕ) (ζ : K) (X : ℕ → Type) [∀ f, Fintype (X f)]
    {D E : Type} (M : (f : ℕ) → Matrix (E × X f) (D × X f) K) (s : ℕ) : Prop :=
  ∃ C : ℕ, ∀ f : ℕ, 0 < f → ∃ c ≤ C * Fintype.card (X f), ∃ t ≤ s,
    PrimeTemplateProgram ℓ f (F f) ζ (M f) c t

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeSpectralCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Converting a full work row and removing its quadratic chirps

The paired column coordinates pack into the digits of the ordinary positive-sign
transform. Negating the frequencies and multiplying by the inverse volume gives
the inverse conversion. For the product query, free input and output phases and
a swap of the output halves recover the unnormalized transform on every row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

variable {ι : Type} [Fintype ι] {ℓ n f A F c s : ℕ} [NeZero ℓ]
variable {K : Type*} [CommRing K] {ζ : K}

/-- Pack two tuples of residues into a single tuple of standard digit representatives. -/
def primePackDigits (e : (ι ⊕ ι) ≃ Fin n) : PrimeSpectrumDigits ι ℓ ≃ (Fin n → Fin ℓ) :=
  (Equiv.sumArrowEquivProdArrow ι ι (ZMod ℓ)).symm.trans
    (e.arrowCongr (ZMod.finEquiv ℓ).toEquiv.symm)

def digitOrdering (h : 2 * Fintype.card ι = n) : (ι ⊕ ι) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa [two_mul] using h)

variable [Invertible (ℓ : K)]

/-- Exponent of the diagonal chirp on one paired tuple. -/
def chirpArgument (x : PrimeSpectrumDigits ι ℓ) : ZMod ℓ := ∑ i, x.1 i * x.2 i

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedBinaryWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three forward binary kernel calls for a unit shear

The exact word in the two-coordinate kernel uses unit diagonal matrices between
forward calls. The eighth-root choice keeps all diagonal entries invertible
in the protected coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R]

/-- The integral two-coordinate Hadamard matrix. -/
def compilerHadamard (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, -1]

/-- The binary kernel in the paper, with `h = 1/2` and `i² = -1`. -/
def protectedBinaryKernel (h i : R) : Matrix (Fin 2) (Fin 2) R :=
  !![(1+i)*h, (1-i)*h; (1-i)*h, (1+i)*h]

/-- One invertible diagonal on a pair of registers. -/
def binaryUnitDiagonal (u v : Rˣ) : Matrix (Fin 2) (Fin 2) R := diagonal ![(u : R), (v : R)]

/-- An alternating matrix word containing exactly `n` forward calls to `C`,
with an invertible diagonal before, between and after the calls. -/
inductive ForwardBinaryWord (C : Matrix (Fin 2) (Fin 2) R) :
    ℕ → Matrix (Fin 2) (Fin 2) R → Prop where
  | diagonal (u v : Rˣ) : ForwardBinaryWord C 0 (binaryUnitDiagonal u v)
  | step {n A} (u v : Rˣ) (h : ForwardBinaryWord C n A) :
      ForwardBinaryWord C (n+1) (binaryUnitDiagonal u v * C * A)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SynchronizedKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronizing local words over a coefficient ring

Each slot applies an arbitrary scaled permutation followed by either the
identity or a Fourier stage. Zero scalings are allowed so a singular diagonal
from elimination fits into the same word.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {I : Type} [Fintype I] [DecidableEq I]

/-- An output permutation with independent, possibly zero, scalings. -/
def kernelMonomial (e : Equiv.Perm I) (c : I → R) : Matrix I I R :=
  fun i j => if e i = j then c i else 0

/-- Synchronized local word with a fixed number of monomial and Fourier slot pairs. -/
def KernelWord (p : ℕ) (ζ : R) : ℕ → Matrix I I R → Prop
  | 0, A => A = 1
  | n+1, A => ∃ (e : Equiv.Perm I) (c : I → R) (F P : Matrix I I R),
      (F = 1 ∨ Nonempty (PrimeFourierSectors p ζ F)) ∧ KernelWord p ζ n P ∧
      A = F * kernelMonomial e c * P

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingShortWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier words on the short coprime factors

Pad each factor of length at most `3 * t ^ 2` to the common radix. The
intermediate FFT uses its own coordinates, and the reduction to geometric
evaluation restores the borrowed registers.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Uniform number of layers for all short Fourier transforms of the working group. -/
def shortWordDepth (t : ℕ) : ℕ := 24000 * (1 + Nat.clog 2 (1+t))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingGridWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-scale Fourier words for a group of small axes

The short radix-power transforms give occupied words for the small coprime
factors of each working length. Good's permutation and the occupied-fibers
lemma give a transform at that length. Applying the one-factor lemma again
realizes the prescribed grid factor. Finally the occupied-fibers lemma
synchronizes these words across all axes of the group.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

/-- Absolute multiplier in the depth bound obtained by two applications of
the occupied-fibers lemma and the single-factor construction. -/
def workingGridDepthConstant : ℕ :=
  fiberDepthFactor 170 * (336 * fiberDepthFactor 14 * 24000 + 1463)

end FiniteFourier
end LinearAlgebra
end OAI
end


