-- Prove2me | Definitions.hex_cf.hex_95.Def_OAIQ684N009
-- name    : OAIQ684N009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:26:20.202682+00:00
-- url     : https://prove2.me/theorems/cf951f39-562f-5d87-a7d8-bb26657944d9
-- title:
--   Definitions bundle OAIQ684N009 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 811 declarations of OpenAI's Lean: 378 definitions, 10 inductive types or structures, 9 instances and 414 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.Enough`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.peak`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.EventuallyReserves`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.nativeIndex`, `OAI.Computability.NearSquareRoot.FixedCandidate.rowClocks`, `OAI.Computability.NearSquareRoot.FixedLayer.RowClock`, `OAI.Computability.NearSquareRoot.FixedLayer.permPassCount`, `OAI.Computability.NearSquareRoot.FixedLayer.permProfileClock`, `OAI.Computability.NearSquareRoot.FixedLayer.phaseClock`, `OAI.Computability.NearSquareRoot.FixedLayer.wordClock`, `OAI.Computability.NearSquareRoot.FixedPoint.blockCoefficient`, `OAI.Computability.NearSquareRoot.FixedPoint.blockLabelsMatch`, `OAI.Computability.NearSquareRoot.FixedPoint.directWalsh`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseAtBlockRank`, `OAI.Computability.NearSquareRoot.FixedPoint.readCoefficient`, `OAI.Computability.NearSquareRoot.FixedPoint.readCoefficientWord`, `OAI.Computability.NearSquareRoot.FixedPoint.roundedWord`, `OAI.Computability.NearSquareRoot.FixedPoint.scaledRootWords`, `OAI.Computability.NearSquareRoot.FixedPoint.shiftedRootWords`, `OAI.Computability.NearSquareRoot.FlatAtlas.Represents`, `OAI.Computability.NearSquareRoot.FlatWalshKernel.bitFactor`, `OAI.Computability.NearSquareRoot.FlatWalshNode.Address`, `OAI.Computability.NearSquareRoot.FlatWalshNode.axisSize`, `OAI.Computability.NearSquareRoot.FlatWalshNode.ordinal`, `OAI.Computability.NearSquareRoot.Generator.Alignment.OldOps`, `OAI.Computability.NearSquareRoot.Generator.Alignment.Ops`, `OAI.Computability.NearSquareRoot.Generator.Alignment.Reads`, `OAI.Computability.NearSquareRoot.Generator.Alignment.booting`, `OAI.Computability.NearSquareRoot.Generator.Alignment.bval`, `OAI.Computability.NearSquareRoot.Generator.Alignment.newAction`, `OAI.Computability.NearSquareRoot.Generator.Alignment.newSign`, `OAI.Computability.NearSquareRoot.Generator.Alignment.readOld`, `OAI.Computability.NearSquareRoot.Generator.Alignment.rows`, `OAI.Computability.NearSquareRoot.Generator.Alignment.staying`, `OAI.Computability.NearSquareRoot.Generator.Alignment.tagged`, `OAI.Computability.NearSquareRoot.Generator.Alignment.unwindAction`, `OAI.Computability.NearSquareRoot.Generator.CompactRows.buffer`, `OAI.Computability.NearSquareRoot.Generator.CompactRows.classify`, `OAI.Computability.NearSquareRoot.Generator.CompactRows.rankBuf`, `OAI.Computability.NearSquareRoot.Generator.CompactRows.rankLetter` and 348 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeAffineStage`, `FiniteFourier_PrimeBitLetter`, `FiniteFourier_PrimeBitRectangles`, `FiniteFourier_PrimeCommonChartAgreement`, `FiniteFourier_PrimeCyclotomicExtension`, `FiniteFourier_PrimeCyclotomicRepair`, `FiniteFourier_PrimeEndpointAuxiliary`, `FiniteFourier_PrimeEndpointColumnPairs`, `FiniteFourier_PrimeEndpointLabel`, `FiniteFourier_PrimeEndpointLabelCoordinates`, `FiniteFourier_PrimeEndpointPairCost`, `FiniteFourier_PrimeEndpointPrograms`, `FiniteFourier_PrimeFixedRepair`, `FiniteFourier_PrimeFixedWidth`, `FiniteFourier_PrimeMonomialFactors`, `FiniteFourier_PrimeOrdinaryPencil`, `FiniteFourier_PrimePredictor`, `FiniteFourier_PrimeQuery`, `FiniteFourier_PrimeRectangleCharged`, `FiniteFourier_PrimeRectangleCounts`, `FiniteFourier_PrimeRectangleGeometry`, `FiniteFourier_PrimeRectanglePairing`, `FiniteFourier_PrimeRectangleSystem`, `FiniteFourier_PrimeRectangleTransfer`, `FiniteFourier_PrimeRectangleWeights`, `FiniteFourier_PrimeRoutingGram`, `FiniteFourier_PrimeWindowPencil`, `FiniteFourier_PrimeWindowRepair`, `NearSquareRoot_FixedCandidateCRTJoint`, `NearSquareRoot_FixedCandidateCRTJointBudget`, `NearSquareRoot_FixedCandidateGuard`, `NearSquareRoot_FixedCandidateJointParameters`, `NearSquareRoot_FixedCandidateThreshold`, `NearSquareRoot_FixedCandidateTuples`, `NearSquareRoot_FixedLayerClock`, `NearSquareRoot_FixedLayerEffective`, `NearSquareRoot_FixedLayerPermutationRunOrderClock`, `NearSquareRoot_FixedLayerPermutationRunPoint`, `NearSquareRoot_InterchangeBQuestLocal`, `NearSquareRoot_InterchangeBatch`, `NearSquareRoot_InterchangeBeadConvert`, `NearSquareRoot_InterchangeBeadThreshold`, `NearSquareRoot_InterchangeContractedFrame`, `NearSquareRoot_InterchangeFlatAtlasMask`, `NearSquareRoot_InterchangeLabelBudget`, `NearSquareRoot_InterchangeLabelRectangles`, `NearSquareRoot_InterchangeNumericMinor`, `NearSquareRoot_InterchangeOpcodeTypes`, `NearSquareRoot_InterchangePackedPencil`, `NearSquareRoot_InterchangePackedRequest`, `NearSquareRoot_InterchangeROMFrame`, `NearSquareRoot_InterchangeROMLeaf`, `NearSquareRoot_InterchangeROMRecursion`, `NearSquareRoot_InterchangeROMRepairCompiler`, `NearSquareRoot_InterchangeROMRepairFinite`, `NearSquareRoot_InterchangeROMRepairLower`, `NearSquareRoot_InterchangeROMRepairLowerSizes`, `NearSquareRoot_InterchangeROMRepairLowerWitness`, `NearSquareRoot_InterchangeROMRepairPR`, `NearSquareRoot_InterchangeROMRepairPRDecode`, `NearSquareRoot_InterchangeROMRepairPRMatrix`, `NearSquareRoot_InterchangeROMRepairReindex`, `NearSquareRoot_InterchangeROMTableArithmetic`, `NearSquareRoot_InterchangeRectangle`, `NearSquareRoot_InterchangeSlots`, `NearSquareRoot_InterchangeSpecialization`, `NearSquareRoot_InterchangeSpectralComponents`, `NearSquareRoot_InterchangeStageCost`, `NearSquareRoot_InterchangeStageFamily`, `NearSquareRoot_InterchangeStageLedger`, `NearSquareRoot_InterchangeStageLocalWord`, `NearSquareRoot_InterchangeStagePhysical`, `NearSquareRoot_InterchangeStageRoute`, `NearSquareRoot_InterchangeStageScriptCost`, `NearSquareRoot_InterchangeStageTransport`, `NearSquareRoot_InterchangeStarFamily`, `NearSquareRoot_InterchangeStarGather`, `NearSquareRoot_InterchangeStarOrder`, `NearSquareRoot_InterchangeSupportCompile`, `NearSquareRoot_InterchangeTemplateCost`, `NearSquareRoot_InterchangeTemplateData`, `NearSquareRoot_InterchangeTemplateMasks`, `NearSquareRoot_InterchangeTemplateSearch`, `NearSquareRoot_InterchangeTriangular`, `NearSquareRoot_KernelAutomatonCompose`, `NearSquareRoot_KernelAutomatonPhase`, `NearSquareRoot_KernelComputableAddressLeaves`, `NearSquareRoot_KernelComputableDyadic`, `NearSquareRoot_KernelComputableTemplateSearch`, `NearSquareRoot_KernelComputableWidthCheck`, `NearSquareRoot_KernelEndpointCross`, `NearSquareRoot_KernelGeneratedRepair`, `NearSquareRoot_KernelPassAxes`, `NearSquareRoot_KernelPassBank`, `NearSquareRoot_KernelPassCharged`, `NearSquareRoot_KernelPassChargedFrame`, `NearSquareRoot_KernelPassEndpointPair`, `NearSquareRoot_KernelPassEndpoints`, `NearSquareRoot_KernelPassFactors`, `NearSquareRoot_KernelPassFreeGeometry`, `NearSquareRoot_KernelPassFrequency`, `NearSquareRoot_KernelPassHermite`, `NearSquareRoot_KernelPassLabelBank`, `NearSquareRoot_KernelPassMatrixTable`, `NearSquareRoot_KernelPassPartial`, `NearSquareRoot_KernelPassRectBank`, `NearSquareRoot_KernelPassRectBinary`, `NearSquareRoot_KernelPassRectPencil`, `NearSquareRoot_KernelPassRepairAssembly`, `NearSquareRoot_KernelPassSaving`, `NearSquareRoot_KernelPassStageFrequency`, `NearSquareRoot_KernelPencilCoordinates`, `NearSquareRoot_KernelPencilDescent`, `NearSquareRoot_KernelPencilSearch`, `NearSquareRoot_KernelPencilSpectralTable`, `NearSquareRoot_KernelRepairBatch`, `NearSquareRoot_KernelRepairCoordinates`, `NearSquareRoot_KernelRepairSearch`, `NearSquareRoot_KernelScaleIndex`, `NearSquareRoot_KernelScaleSpectator`, `NearSquareRoot_KernelSwapRepair`, `NearSquareRoot_PhysicalBoxPhase`, `NearSquareRoot_PhysicalWalshBase`, `NearSquareRoot_PhysicalWalshBaseField`, `NearSquareRoot_PhysicalWalshBaseNorm`, `NearSquareRoot_PhysicalWalshElementarySchedule`, `NearSquareRoot_PhysicalWalshMint`, `NearSquareRoot_PhysicalWalshNode`, `NearSquareRoot_PhysicalWalshNodeEnvelope`, `NearSquareRoot_PhysicalWalshNodeFuel`, `NearSquareRoot_PhysicalWalshNodeSpec`, `NearSquareRoot_PhysicalWalshOpen`, `NearSquareRoot_PhysicalWalshPadding`, `NearSquareRoot_PhysicalWalshPaddingHeader`, `NearSquareRoot_PhysicalWalshPieceExecution`, `NearSquareRoot_PhysicalWalshPieceGeometry`, `NearSquareRoot_PhysicalWalshPieceHeaders`, `NearSquareRoot_PhysicalWalshSequence`, `NearSquareRoot_PhysicalWalshSwapCodec`, `NearSquareRoot_PhysicalWalshSweep`, `NearSquareRoot_PrecisionButterflyLayer`, `NearSquareRoot_PrecisionChirpAccumulator`, `NearSquareRoot_PrecisionFlatWalshKernel`, `NearSquareRoot_PrecisionFlatWalshKernelAddress`, `NearSquareRoot_PrecisionFlatWalshNodeIdeal`, `NearSquareRoot_PrecisionFlatWalshNodeIndex`, `NearSquareRoot_PrecisionGridBlockPass`, `NearSquareRoot_PrecisionGridPreparedPass`, `NearSquareRoot_PrecisionGridRecover`, `NearSquareRoot_PrecisionSlotSchedule`, `NearSquareRoot_PrecisionSlotTable`, `NearSquareRoot_ScheduleGeneratorAlignRows`, `NearSquareRoot_ScheduleGeneratorAlphabetRows`, `NearSquareRoot_ScheduleGeneratorCompactFormula`, `NearSquareRoot_ScheduleGeneratorCompactOneHot`, `NearSquareRoot_ScheduleGeneratorCompactRanks`, `NearSquareRoot_ScheduleGeneratorExpandFormula`, `NearSquareRoot_ScheduleGeneratorFunction`, `NearSquareRoot_ScheduleGeneratorIndexedRules`, `NearSquareRoot_ScheduleGeneratorPhase`, `NearSquareRoot_ScheduleGeneratorPhaseLists`, `NearSquareRoot_ScheduleGeneratorPhaseReady`, `NearSquareRoot_ScheduleGeneratorPresentation`, `NearSquareRoot_ScheduleGeneratorPublicRoute`, `NearSquareRoot_ScheduleGeneratorROMPipeline`, `NearSquareRoot_ScheduleGeneratorSequenceRows`, `NearSquareRoot_ScheduleGeneratorStackFormula`, `NearSquareRoot_ScheduleGeneratorStackRows`, `NearSquareRoot_ScheduleGeneratorStaged`, `NearSquareRoot_ScheduleGeneratorStagingCore`, `NearSquareRoot_ScheduleGeneratorStagingDigit`, `NearSquareRoot_ScheduleGeneratorStagingOutput`, `NearSquareRoot_ScheduleGeneratorSyntaxComplete`, `NearSquareRoot_ScheduleInterpreterInit`, `NearSquareRoot_ScheduleInterpreterOutput`, `NearSquareRoot_ScheduleInterpreterSlotBackground`, `NearSquareRoot_ScheduleInterpreterSlotLayout`, `NearSquareRoot_ScheduleRegisterMapping`, `NearSquareRoot_ScheduleStagingBank`, `NearSquareRoot_ScheduleStagingCall`, `NearSquareRoot_ScheduleStagingDigit`, `NearSquareRoot_ScheduleStagingOffer`, `NearSquareRoot_ScheduleStagingPorts`, `NearSquareRoot_ScheduleStagingPrivate`, `NearSquareRoot_ScheduleStagingPublish`, `NearSquareRoot_ScheduleStagingReject`, `NearSquareRoot_ScheduleStagingReset`, `NearSquareRoot_ScheduleStagingStartupRoute`, `NearSquareRoot_ScheduleStagingWidth`, `NearSquareRoot_SelectedKernelProfiles`, `NearSquareRoot_SynchronizedAssembly`, `NearSquareRoot_SynchronizedAuxiliaryLayout`, `NearSquareRoot_SynchronizedAxisLayout`, `NearSquareRoot_SynchronizedAxisProduct`, `NearSquareRoot_SynchronizedBatchDecode`, `NearSquareRoot_SynchronizedBatchPhaseRead`, `NearSquareRoot_SynchronizedBlocks`, `NearSquareRoot_SynchronizedBorrowedPass`, `NearSquareRoot_SynchronizedBorrowedPhases`, `NearSquareRoot_SynchronizedBorrowing`, `NearSquareRoot_SynchronizedBoxDecode`, `NearSquareRoot_SynchronizedBoxLayout`, `NearSquareRoot_SynchronizedBoxPlanDepth`, `NearSquareRoot_SynchronizedBoxWord`, `NearSquareRoot_SynchronizedDilation`, `NearSquareRoot_SynchronizedDilationPairs`, `NearSquareRoot_SynchronizedFiberWord`, `NearSquareRoot_SynchronizedFixedSemantics`, `NearSquareRoot_SynchronizedHalfTables`, `NearSquareRoot_SynchronizedLayerTensor`, `NearSquareRoot_SynchronizedLayers`, `NearSquareRoot_SynchronizedLowerSemantics`, `NearSquareRoot_SynchronizedNorm`, `NearSquareRoot_SynchronizedPaddedChirp`, `NearSquareRoot_SynchronizedPaddedSymbol`, `NearSquareRoot_SynchronizedPadding`, `NearSquareRoot_SynchronizedPermutationBudgetPhysical`, `NearSquareRoot_SynchronizedPermutationSweepFFT`, `NearSquareRoot_SynchronizedRadix`, `NearSquareRoot_SynchronizedRecovery`, `NearSquareRoot_SynchronizedRestoreCircuit`, `NearSquareRoot_SynchronizedScheduleStages`, `NearSquareRoot_SynchronizedSelected`, `NearSquareRoot_SynchronizedShortAxis`, `NearSquareRoot_SynchronizedShortTransform`, `NearSquareRoot_SynchronizedSlotTable`, `NearSquareRoot_SynchronizedStageAdjoint`, `NearSquareRoot_SynchronizedStageUnitary`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N000`, `OAIQ684N001`, `OAIQ684N002` and `OAIQ684N003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N014` and `OAIQ684N016`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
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
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_cb.hex_08.Def_OAIQ684N000
import Definitions.hex_41.hex_4d.Def_OAIQ684N001
import Definitions.hex_de.hex_6f.Def_OAIQ684N002
import Definitions.hex_f1.hex_b6.Def_OAIQ684N003

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeMonomialFactors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-degree polynomials as sums of fixed-length products -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial
noncomputable section

variable {K σ : Type*} [CommRing K] [Nontrivial K]

/-- Including a scalar in one factor and padding by ones gives exactly `b`
affine factors even for constant terms and monomials of degree exactly `b`. -/
theorem monomial_eq_prod_affine {d : σ →₀ ℕ} (c : K) {b : ℕ} (hb : 0 < b)
    (hd : d.sum (fun _ n => n) ≤ b) :
    ∃ f : Fin b → MvPolynomial σ K, (∀ i, (f i).totalDegree ≤ 1) ∧ monomial d c = ∏ i, f i := by
  classical
  have aux (m : Multiset σ) : ∀ n : ℕ, 0 < n → m.card ≤ n →
      ∃ f : Fin n → MvPolynomial σ K, (∀ i, (f i).totalDegree ≤ 1) ∧
        monomial m.toFinsupp c = ∏ i, f i := by
    induction m using Multiset.induction_on with
    | empty =>
      intro n hn _
      let j : Fin n := ⟨0, hn⟩
      refine ⟨fun i => if j = i then C c else 1, ?_, ?_⟩
      · intro i
        by_cases hi : j = i <;> simp [hi]
      · simp [Multiset.toFinsupp_zero, ← C_apply]
    | cons a m ih =>
      rintro (_ | n) hn hm
      · omega
      by_cases hn0 : n = 0
      · subst n
        refine ⟨fun _ => monomial (a ::ₘ m).toFinsupp c, ?_, by simp⟩
        intro _
        apply (totalDegree_monomial_le _ _).trans
        simpa only [← Finsupp.card_toMultiset, Multiset.toFinsupp_toMultiset] using hm
      · obtain ⟨f, hdeg, hf⟩ := ih n (Nat.pos_of_ne_zero hn0) (by simpa using hm)
        refine ⟨Fin.cons (X a) f, ?_, ?_⟩
        · intro i
          exact Fin.cases (by simp) (fun j => hdeg j) i
        · rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, ← hf]
          rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
            X, monomial_mul_monomial, one_mul]
  simpa only [Finsupp.toMultiset_toFinsupp] using aux d.toMultiset b hb
    (by simpa only [Finsupp.card_toMultiset, Function.id_def] using hd)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQuery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Translating the frequency sum by one multiplies it by `ζ^b`. A unit
difference therefore annihilates the sum only when the sum vanishes. -/
theorem digitPhase_orthogonality_of_unit_sub (hζ : IsPrimitiveRoot ζ ℓ)
    (hu : ∀ n : ℕ, 0 < n → n < ℓ → IsUnit (ζ ^ n - 1)) (b : ZMod ℓ) :
    ∑ z : ZMod ℓ, digitPhase hζ (z * b) = if b = 0 then (ℓ : K) else 0 := by
  by_cases hb : b = 0
  · simp [hb, ZMod.card]
  rw [ite_eq_right hb]
  let S := ∑ z : ZMod ℓ, digitPhase hζ (z * b)
  have hshift : digitPhase hζ b * S = S := calc
    _ = ∑ z : ZMod ℓ, digitPhase hζ ((1 + z) * b) := by
      simp [S, add_mul, AddChar.map_add_eq_mul, Finset.mul_sum]
    _ = S := Equiv.sum_comp (Equiv.addLeft (1 : ZMod ℓ)) (fun z : ZMod ℓ => digitPhase hζ (z * b))
  apply (hu b.val (ZMod.val_pos.mpr hb) b.val_lt).isRegular.left
  change (ζ^b.val - 1) * S = (ζ^b.val - 1) * 0
  rw [sub_mul, ← digitPhase_apply hζ b, hshift, one_mul, sub_self, mul_zero]

theorem PrimeSpectrumOrthogonal.of_unit_sub (hζ : IsPrimitiveRoot ζ ℓ)
    (hu : ∀ n : ℕ, 0 < n → n < ℓ → IsUnit (ζ ^ n - 1)) : PrimeSpectrumOrthogonal hζ :=
  ⟨digitPhase_orthogonality_of_unit_sub hζ hu⟩

end Coefficients

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimePredictor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRowIndices _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRows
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

noncomputable def queryPowerValues (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ) :
    Fin m × ZMod ℓ → K := fun p => digitPhase hζ (p.2 * k p.1)

noncomputable def residueIndicator (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β u : ZMod ℓ) :
    QueryPolynomial ℓ m K :=
  C (Ring.inverse (ℓ : K)) * ∑ a : ZMod ℓ, C (digitPhase hζ (a * (β-u))) *
    (if a = 0 then 1 else X (j,a))

theorem residueIndicator_degree (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β u : ZMod ℓ) :
    (residueIndicator hζ j β u).totalDegree ≤ 1 := by
  unfold residueIndicator
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  cases subsingleton_or_nontrivial K with
  | inl h =>
    simp [Subsingleton.elim (ite _ _ _) (0 : QueryPolynomial ℓ m K)]
  | inr h => split <;> simp

theorem eval_residueIndicator (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k : Fin m → ZMod ℓ)
    (j : Fin m) (β u : ZMod ℓ) :
    eval (queryPowerValues hζ k) (residueIndicator hζ j β u) =
      if k j + β = u then 1 else 0 := by
  let e := eval (queryPowerValues hζ k)
  have term (a : ZMod ℓ) :
      e (C (digitPhase hζ (a * (β-u))) * (if a = 0 then 1 else X (j,a))) =
        digitPhase hζ (a * (k j + β-u)) := by
    by_cases ha : a = 0
    · simp [e, ha]
    · simp only [e, ite_eq_right_iff.mpr (fun h => (ha h).elim), map_mul, eval_C, eval_X, queryPowerValues,
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
  change e _ = _
  unfold residueIndicator
  rw [map_mul, map_sum, Finset.sum_congr rfl (fun a _ => term a),
    PrimeSpectrumOrthogonal.sum_eq (hζ := hζ)]
  by_cases h : k j + β = u <;> simp [e, sub_eq_zero, h, Ring.inverse_mul_cancel _ hu]

noncomputable def countSeries (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β : ZMod ℓ) :
    PowerSeries (QueryPolynomial ℓ m K) :=
  PowerSeries.mk fun d => if d = 0 then 1 else
    ∑ u : ZMod ℓ, C ((u.val.choose d : ℕ) : K) * residueIndicator hζ j β u

theorem weightedDegree_count (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β : ZMod ℓ) :
    weightedDegree (countSeries hζ j β) := by
  intro d
  rw [countSeries, PowerSeries.coeff_mk]
  split
  · simp
  · apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C, zero_add]
    exact (residueIndicator_degree hζ j β u).trans (by omega)

/-- Coefficient h of the shifted generating series has query degree at most h. -/
theorem weightedDegree_series (hζ : IsPrimitiveRoot ζ ℓ) (β : Fin m → ZMod ℓ) (u : ℤ) :
    weightedDegree (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) *
      ∏ j, countSeries hζ j (β j)) := by
  apply weightedDegree_mul (weightedDegree_binomial _)
  apply Finset.prod_induction _ _ (fun _ _ h₁ h₂ => weightedDegree_mul h₁ h₂)
  · simpa using (weightedDegree_binomial (K := K) (σ := Fin m × ZMod ℓ) 0)
  · intro j _
    exact weightedDegree_count hζ j (β j)

theorem eval_countSeries (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k β : Fin m → ZMod ℓ) (j : Fin m) :
    PowerSeries.map (eval (queryPowerValues hζ k)) (countSeries hζ j (β j)) =
      PowerSeries.binomialSeries K ((k j + β j).val : ℤ) := by
  ext d
  rw [PowerSeries.coeff_map, countSeries, PowerSeries.coeff_mk,
    PowerSeries.binomialSeries_coeff, Ring.choose_natCast, natCast_zsmul,
    nsmul_eq_mul, mul_one]
  split
  · rename_i hd
    simp [hd]
  · simp only [map_sum, map_mul, eval_C, eval_residueIndicator hζ hu, mul_ite, mul_one, mul_zero]
    simp

/-- A polynomial of degree at most D in the nonconstant powers of the m
queries. The integer window start may be negative. -/
noncomputable def countPredictor (hζ : IsPrimitiveRoot ζ ℓ) (β : Fin m → ZMod ℓ) (u : ℤ) (D : ℕ) :
    QueryPolynomial ℓ m K :=
  C (digitPhase hζ ((u : ZMod ℓ) - ∑ j, β j)) *
    ∑ h ∈ Finset.range (D+1), C ((ζ-1)^h) * PowerSeries.coeff h
      (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) * ∏ j, countSeries hζ j (β j))

theorem countPredictor_totalDegree (hζ : IsPrimitiveRoot ζ ℓ) (β : Fin m → ZMod ℓ) (u : ℤ) (D : ℕ) :
    (countPredictor hζ β u D).totalDegree ≤ D := by
  unfold countPredictor
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro h hh
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  exact (weightedDegree_series hζ β u h).trans (by simpa using Finset.mem_range.mp hh)


theorem eval_count_series_product (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k β : Fin m → ZMod ℓ) (u : ℤ) :
    PowerSeries.map (eval (queryPowerValues hζ k))
      (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) *
        ∏ j, countSeries hζ j (β j)) =
      PowerSeries.binomialSeries K ((shiftedCount k β : ℤ) - u) := by
  let e := eval (queryPowerValues hζ k)
  have hmap : PowerSeries.map e
      (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u)) =
        PowerSeries.binomialSeries K (-u) := by
    ext t
    simp [PowerSeries.coeff_map, e, zsmul_eq_mul]
  have hprod (s : Finset (Fin m)) : (∏ j ∈ s, PowerSeries.binomialSeries K ((k j + β j).val : ℤ)) =
      PowerSeries.binomialSeries K (∑ j ∈ s, ((k j + β j).val : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.binomialSeries_add, ih]
  rw [map_mul, map_prod, hmap]
  simp_rw [eval_countSeries hζ hu]
  rw [hprod, ← PowerSeries.binomialSeries_add]
  congr 1
  simp [shiftedCount, sub_eq_add_neg, add_comm]

/-- On every frequency whose shifted count lies inside the integer window,
the predictor is the exact product of the query eigenvalues. -/
theorem eval_countPredictor_of_orthogonal (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k β : Fin m → ZMod ℓ)
    {u : ℤ} {D : ℕ} (hlo : u ≤ shiftedCount k β) (hhi : (shiftedCount k β : ℤ) ≤ u + D) :
    eval (queryPowerValues hζ k) (countPredictor hζ β u D) =
      ∏ j, digitPhase hζ (k j) := by
  let n := ((shiftedCount k β : ℤ) - u).toNat
  have hn : (n : ℤ) = (shiftedCount k β : ℤ) - u := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  have hD : n ≤ D := by omega
  let P := PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) * ∏ j, countSeries hζ j (β j)
  have hcoeff (d : ℕ) : eval (queryPowerValues hζ k) (PowerSeries.coeff d P) =
      (n.choose d : K) := by
    rw [← PowerSeries.coeff_map]
    dsimp only [P]
    rw [eval_count_series_product hζ hu, ← hn, PowerSeries.binomialSeries_coeff,
      Ring.choose_natCast, natCast_zsmul, nsmul_eq_mul, mul_one]
  have hsum : ∑ h ∈ Finset.range (D+1), (ζ-1)^h * (n.choose h : K) = ζ^n := by
    calc
      _ = ∑ h ∈ Finset.range (n+1), (ζ-1)^h * (n.choose h : K) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (by simpa using hi : n < i)]
      _ = ((ζ-1)+1)^n := by rw [add_pow]; simp
      _ = _ := by rw [sub_add_cancel]
  change eval _ (C _ * ∑ h ∈ Finset.range (D+1), C _ * PowerSeries.coeff h P) = _
  simp only [map_mul, map_sum, eval_C, hcoeff, hsum]
  have hphase : digitPhase hζ (n : ZMod ℓ) = ζ^n := AddChar.zmodChar_apply' _ _
  have hprod (s : Finset (Fin m)) : ∏ j ∈ s, digitPhase hζ (k j) = digitPhase hζ (∑ j ∈ s, k j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, AddChar.map_add_eq_mul, ih]
  rw [← hphase, ← AddChar.map_add_eq_mul, hprod]
  congr 1
  have hz : (n : ZMod ℓ) = (shiftedCount k β : ZMod ℓ) - (u : ZMod ℓ) := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod ℓ)) hn
  rw [hz]
  simp [shiftedCount, Finset.sum_add_distrib]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeAffineStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient matrices for the predictor's pencil stages -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial Matrix Finset
noncomputable section

/-- Write any affine query-power matrix with only strictly positive powers,
combining all zero-power coefficients into one constant matrix. -/
theorem exists_queryPencil_coefficients {K I : Type*} [CommRing K] {ℓ m : ℕ} [NeZero ℓ]
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) (L : Matrix I I (MvPolynomial (Fin m × ZMod ℓ) K))
    (haff : ∀ i j, (L i j).totalDegree ≤ 1) :
    ∃ (A₀ : Matrix I I K) (A : Fin m → ZMod ℓ → Matrix I I K), ∀ k,
      L.map (eval (queryPowerValues hζ k)) =
        A₀ + ∑ j, ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, queryPowerValues hζ k (j,a) • A j a := by
  classical
  obtain ⟨B,C,hBC⟩ := affinePencil_coefficients L haff
  refine ⟨B + ∑ j, C (j,0), fun j a => C (j,a), fun k => ?_⟩
  rw [hBC, Fintype.sum_prod_type]
  have hsplit (j : Fin m) :
      (∑ a, queryPowerValues hζ k (j,a) • C (j,a)) =
      C (j,0) + ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, queryPowerValues hζ k (j,a) • C (j,a) := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod ℓ))]
    simp [queryPowerValues, add_comm]
  simp only [hsplit, sum_add_distrib, add_assoc]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeBitLetter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- The data stored for an equality cut or a cut at a particular bit. -/
noncomputable def BitRecord (b : ℕ) : Option (Fin b) → Type
  | none => BitLetter b
  | some i => (Fin i.val → Bool) × Bool

noncomputable instance instFintypeBitRecord (b : ℕ) (c : Option (Fin b)) : Fintype (BitRecord b c) := by
  cases c <;> dsimp only [BitRecord, BitLetter] <;> infer_instance

/-- The source stores its prefix and its bit at the cut. -/
noncomputable def leftBitRecord {b : ℕ} (c : Option (Fin b)) (v : BitLetter b) : BitRecord b c :=
  match c with
  | none => v
  | some i => (fun j => v (j.castLE i.isLt.le), v i)

/-- The destination stores its prefix and the complement of its bit at the cut. -/
noncomputable def rightBitRecord {b : ℕ} (c : Option (Fin b)) (w : BitLetter b) : BitRecord b c :=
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRoutingGram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def feature {ℓ L q : ℕ} (v : RoutingLabel L q) : Match L q → ZMod ℓ
  | .inl _ => 1
  | .inr (i, a) => if v i = a then 1 else 0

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

noncomputable def gramVector {ℓ L q : ℕ} (v : RoutingLabel L q) : GramIndex ℓ L q → ZMod ℓ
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeBitRectangles
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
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

/-- Each pattern specifies which letter data to retain at each position. -/
noncomputable abbrev BitRectangle (L b : ℕ) := (c : BitCuts L b) × (∀ i, BitRecord b (c i))

variable {L b : ℕ}

noncomputable def bitEndpoint (record : ∀ c : Option (Fin b), BitLetter b → BitRecord b c)
    (R : BitRectangle L b) : Set (BitLabel L b) :=
  {v | ∀ i, R.2 i = record (R.1 i) (v i)}

/-- The source side of the rectangle. -/
noncomputable def bitSources (R : BitRectangle L b) : Set (BitLabel L b) := bitEndpoint leftBitRecord R

/-- The target side of the rectangle. At a cut the target bit is opposite to the stored bit. -/
noncomputable def bitTargets (R : BitRectangle L b) : Set (BitLabel L b) := bitEndpoint rightBitRecord R

noncomputable def bitEndpointEquiv (record : ∀ c : Option (Fin b), BitLetter b → BitRecord b c)
    (v : BitLabel L b) : BitCuts L b ≃ {R : BitRectangle L b // v ∈ bitEndpoint record R} where
  toFun c := ⟨⟨c, fun i => record (c i) (v i)⟩, fun _ => rfl⟩
  invFun R := R.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨c, data⟩, hd⟩
    apply Subtype.ext
    exact congrArg (Sigma.mk c) (funext fun i => (hd i).symm)

/-- Every source label occurs in exactly one rectangle per cut pattern. -/
theorem card_bitSource_incidence (v : BitLabel L b) :
    Fintype.card {R : BitRectangle L b // v ∈ bitSources R} = (1 + b) ^ L := by
  calc
    _ = Fintype.card (BitCuts L b) := Fintype.card_congr (bitEndpointEquiv leftBitRecord v).symm
    _ = _ := by simp [BitCuts, Nat.add_comm]

/-- The same incidence count holds on the target side. -/
theorem card_bitTarget_incidence (w : BitLabel L b) :
    Fintype.card {R : BitRectangle L b // w ∈ bitTargets R} = (1 + b) ^ L := by
  calc
    _ = Fintype.card (BitCuts L b) := Fintype.card_congr (bitEndpointEquiv rightBitRecord w).symm
    _ = _ := by simp [BitCuts, Nat.add_comm]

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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointAuxiliary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable {C J U L H R : Type*}

section Additive

variable [AddCommGroup L] [AddCommGroup H] [AddCommGroup R]

/-- Extend an additive chart on the paired auxiliary array across all
distinguished digits. Its summation direction is independent of the query. -/
noncomputable def endpointAuxAddChart (e : H × R ≃+ EndpointDigitPairs C U L) :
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
noncomputable def endpointAuxPairedAddChart {H₁ H₂ R₁ R₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonChartAgreement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform spectator coordinates for the ordinary prime queries

CNumbering the distinguished coordinates other than `j` by `j.succAbove`
identifies the common-kernel chart with the physical chart of the endpoint
factorization. In this ordering all query indices use the same address type.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ m : ℕ} {C J U E L : Type*}

/-- Uniform numbering of both spectator arrays, skipping the selected slot. -/
noncomputable def primeCommonUniformSpectators (j : Fin (m+1)) :
    PrimeCommonSpectators C j ℓ ≃ EndpointDigitPairs C (Fin m) (ZMod ℓ) :=
  let e := ((Equiv.refl C).prodCongr (finSuccAboveEquiv j).symm).arrowCongr (Equiv.refl (ZMod ℓ))
  (e.prodCongr e).trans endpointDigitCurry

/-- Converting the spectator to its uniform order turns the common-kernel
chart into the physical chart on curried ordinary digits. -/
theorem primeCommonQueryChart_uniform [AddCommGroup E] [Module (ZMod ℓ) E]
    (j : Fin (m+1)) (p q : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ)) :
    (primeCommonQueryChart (C := C) j (primeCommonLabelMap p) (primeCommonLabelMap q)).trans
      ((Equiv.refl _).prodCongr (primeCommonUniformSpectators j)) =
    endpointDigitCurry.trans (endpointQueryPhysicalChart j p.toEquiv q.toEquiv) := by
  ext x <;> rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCyclotomicExtension
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Raising the extension generator to the complementary prime power gives the
smaller clock root, with unit differences from one in all interior powers. -/
theorem primeCyclotomicRoot_power_data [Nontrivial R] {ζ : R} (a k : ℕ)
    (hk : k ≤ a + 1) (hp : IsUnit (p : R)) (hpow : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) :
    let ξ := primeCyclotomicRoot ζ p a ^ p ^ (a + 1 - k)
    IsPrimitiveRoot ξ (p ^ k) ∧ ∀ i, 0 < i → i < p ^ k → IsUnit (ξ ^ i - 1) := by
  let : Nontrivial (PrimeCyclotomicExtension ζ p a) := primeCyclotomicExtension_nontrivial ζ a
  have hη := primeCyclotomicRoot_map_primitive a hp hpow hsum (RingHom.id _)
  let e := p ^ (a + 1 - k)
  have he : 0 < e := pow_pos (Fact.out : p.Prime).pos _
  have htotal : p ^ (a + 1) = e * p ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  refine ⟨hη.pow (pow_pos (Fact.out : p.Prime).pos _) htotal, ?_⟩
  intro i hi hlt
  have hindex : e * i < p ^ (a + 1) := by rw [htotal]; exact Nat.mul_lt_mul_of_pos_left hlt he
  have hz : 0 < p ^ (a + 1) := pow_pos (Fact.out : p.Prime).pos _
  have hne : (⟨e*i, hindex⟩ : Fin (p ^ (a + 1))) ≠ ⟨0, hz⟩ := by
    intro hh
    exact (Nat.mul_pos he hi).ne' (congrArg Fin.val hh)
  simpa only [← pow_mul, pow_zero] using
    (primeCyclotomicNodes_pairwise_of_sum a hp hpow hsum le_rfl hne)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable (hζ : IsPrimitiveRoot ζ ℓ) (S : V ≃ₗ[K] (ν → K)) (k : ν → Fin m → ZMod ℓ)
variable (L : (Fin m → ZMod ℓ) →
  Matrix (Fin h → Fin b) (Fin h → Fin b) (MvPolynomial (Fin m × ZMod ℓ) K))

/-- Apply one specialized pencil to each shift block in the spectral basis. -/
noncomputable def countPencilStep (x : Fin (ℓ ^ m * b ^ h) → V) (i : Fin (ℓ ^ m * b ^ h)) : V :=
  let e := clockShiftRowEquivFin ℓ m b h
  let r := e.symm i
  S.symm fun ω => (((L r.1).map (eval (queryPowerValues hζ (k ω)))) *ᵥ
    fun a => S (x (e (r.1, a))) ω) r.2

/-- In a fixed shift block, repeated pencil steps act by the corresponding matrix power. -/
theorem countPencilStep_iterate_block (n : ℕ) (x : Fin (ℓ ^ m * b ^ h) → V)
    (β : Fin m → ZMod ℓ) (ω : ν) :
    (fun a => S ((countPencilStep hζ S k L)^[n] x (clockShiftRowEquivFin ℓ m b h (β, a))) ω) =
      ((L β).map (eval (queryPowerValues hζ (k ω)))) ^ n *ᵥ
        fun a => S (x (clockShiftRowEquivFin ℓ m b h (β, a))) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    funext a
    simp only [Function.iterate_succ_apply', countPencilStep, Equiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]

/-- After `b` stages, each scalar predictor multiplies every row in its own shift block. -/
theorem countPencilStep_iterate_predictor {u : ℤ} {D : ℕ}
    (hL : ∀ β, (L β) ^ b = countPredictor hζ β u D • 1)
    (x : Fin (ℓ ^ m * b ^ h) → V) (i : Fin (ℓ ^ m * b ^ h)) (ω : ν) :
    S ((countPencilStep hζ S k L)^[b] x i) ω =
      eval (queryPowerValues hζ (k ω))
        (countPredictor hζ ((shiftRowEquivFin ℓ m (b ^ h)).symm i).1 u D) * S (x i) ω := by
  obtain ⟨⟨β, a⟩, rfl⟩ := (clockShiftRowEquivFin ℓ m b h).surjective i
  have hact := congrFun (countPencilStep_iterate_block hζ S k L b x β ω) a
  rw [specialize_matrix_root _ (hL β), Matrix.smul_mulVec, Matrix.one_mulVec] at hact
  simpa [clockShiftRowEquivFin] using hact

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeOrdinaryPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable (hζ : IsPrimitiveRoot ζ ℓ) (S : V ≃ₗ[K] (ν → K)) (k : ν → Fin m → ZMod ℓ)
variable (hQ : ∀ j x ω, S (Q j x) ω = digitPhase hζ (k ω j) * S x ω)

include hQ in
/-- Every power of a query acts by the corresponding Fourier phase. -/
theorem queryPower_spectral_apply (j : Fin m) (a : ZMod ℓ) (x : V) (ω : ν) :
    S ((Q j ^ a.val) x) ω = queryPowerValues hζ (k ω) (j, a) * S x ω := by
  have hp (n : ℕ) : S ((Q j ^ n) x) ω = digitPhase hζ (k ω j) ^ n * S x ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hQ, ih, pow_succ', mul_assoc]
  rw [hp]
  congr 1
  change _ = digitPhase hζ (a * k ω j)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

include hQ in
/-- Under the query eigenvalue hypotheses, the ordinary stage equals the
specialized pencil on every frequency. -/
theorem queryPencilStage_eq_countPencilStep
    (L : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) (MvPolynomial (Fin m × ZMod ℓ) K))
    (hL : ∀ β u, (L β).map (eval (queryPowerValues hζ u)) =
      A₀ β + ∑ j, ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, queryPowerValues hζ u (j, a) • A β j a) :
    queryPencilStage Q A₀ A = countPencilStep hζ S k L := by
  funext x i
  apply S.injective
  ext ω
  simp only [queryPencilStage, countPencilStep, LinearEquiv.apply_symm_apply, map_add, map_sum,
    Pi.add_apply, Finset.sum_apply, queryPower_spectral_apply Q hζ S k hQ, map_smul,
    Pi.smul_apply, smul_eq_mul, hL, add_mulVec, sum_mulVec, smul_mulVec]
  simp only [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- The scalar produced by the count predictor on a numbered row. -/
noncomputable def countPredictorEigenvalue (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ)
    (i : Fin (ℓ ^ m * B)) : R :=
  MvPolynomial.eval (queryPowerValues hζ k)
    (countPredictor hζ ((shiftRowEquivFin ℓ m B).symm i).1
      (repairWindowLower ℓ m) (repairWindowDegree ℓ m))

/-- The multiplier of the product of all the queries at the indicated frequency. -/
noncomputable def countQueryProduct (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ) : R :=
  ∏ j, digitPhase hζ (k j)

theorem countQueryProduct_pow (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ) :
    countQueryProduct hζ k ^ ℓ = 1 := by
  rw [countQueryProduct, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j _
  rw [digitPhase_apply, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

end Ring

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeFixedWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem family_box_factors {σ B R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [Nontrivial R]
    {b : ℕ} (hb : 0 < b) (p : B → MvPolynomial σ R) (hp : ∀ v, (p v).totalDegree ≤ b) :
    ∃ f : B → (σ → Fin (b + 1)) → Fin b → MvPolynomial σ R,
      (∀ v a j, (f v a j).totalDegree ≤ 1) ∧ ∀ v, p v = ∑ a, ∏ j, f v a j := by
  classical
  let e := boxExponent (σ := σ) b
  have hs (v : B) : (p v).support ⊆ Finset.univ.map e := by
    intro d hd
    let a (i : σ) : Fin (b+1) := ⟨d i, Nat.lt_succ_of_le
      ((monomial_le_degreeOf i hd).trans ((degreeOf_le_totalDegree (p v) i).trans (hp v)))⟩
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
  have hex (v : B) (a : σ → Fin (b+1)) :
      ∃ g : Fin b → MvPolynomial σ R, (∀ j, (g j).totalDegree ≤ 1) ∧
        monomial (e a) ((p v).coeff (e a)) = ∏ j, g j := by
    by_cases ha : e a ∈ (p v).support
    · exact monomial_eq_prod_affine _ hb ((le_totalDegree ha).trans (hp v))
    · refine ⟨fun _ => 0, by simp, ?_⟩
      simp [notMem_support_iff.mp ha, hb.ne']
  choose f hf he using hex
  refine ⟨f, hf, fun v => ?_⟩
  simp_rw [← he]
  calc
    p v = ∑ d ∈ (p v).support, monomial d ((p v).coeff d) := (p v).as_sum
    _ = ∑ d ∈ Finset.univ.map e, monomial d ((p v).coeff d) :=
      Finset.sum_subset (hs v) fun _ _ hd => by simp [notMem_support_iff.mp hd]
    _ = _ := Finset.sum_map ..

/-- Uniform size version of the simultaneous matrix-root identity. -/
theorem exists_fixed_width_matrix_roots {ℓ m b : ℕ} [NeZero ℓ] [NeZero b]
    {R B : Type*} [CommRing R] [Nontrivial R] {ξ : R}
    (hpow : ξ ^ b = 1) (hu : ∀ k, 0 < k → k < b → IsUnit (ξ^k-1)) (p : B → MvPolynomial (Fin m × ZMod ℓ) R)
    (hp : ∀ v, (p v).totalDegree ≤ b) :
    ∃ L : B → Matrix (Fin (primeClockDigits ℓ m b) → Fin b)
        (Fin (primeClockDigits ℓ m b) → Fin b) (MvPolynomial (Fin m × ZMod ℓ) R),
      (∀ v x y, ((L v) x y).totalDegree ≤ 1) ∧ ∀ v, (L v) ^ b = p v • 1 := by
  classical
  obtain ⟨g, hdeg, hsum⟩ := family_box_factors (NeZero.pos b) p hp
  let e : ((Fin m × ZMod ℓ) → Fin (b+1)) ≃ Fin (primeClockDigits ℓ m b) :=
    Fintype.equivFinOfCardEq (by simp [primeClockDigits])
  let f (v : B) (i : Fin (primeClockDigits ℓ m b)) := g v (e.symm i)
  refine ⟨fun v => ∑ i, qClockTerm (C ξ) (f v) i, ?_, ?_⟩
  · intro v x y
    dsimp only
    rw [Matrix.sum_apply x y _ (fun i => qClockTerm (C ξ) (f v) i)]
    exact totalDegree_finsetSum_le fun i _ =>
      qClockTerm_affine ξ (f v) (fun k j => hdeg v (e.symm k) j) i x y
  · intro v
    have hp' : (C ξ : MvPolynomial (Fin m × ZMod ℓ) R)^b = 1 := by rw [← map_pow, hpow, map_one]
    have hu' (k : ℕ) (hk : 0 < k) (hb : k < b) :
        IsUnit ((C ξ : MvPolynomial (Fin m × ZMod ℓ) R)^k-1) := by
      simpa only [map_sub, map_pow, map_one] using (hu k hk hb).map (C (σ := Fin m × ZMod ℓ))
    rw [qClock_sum_pow_of_units hp' hu' (f v), hsum v]
    congr 1
    exact e.symm.sum_comp (fun a => ∏ j, g v a j)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeFixedRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- The predictor pencil exists in any nontrivial coefficient ring carrying the
clock root and unit differences of its powers. -/
theorem exists_primeRepairPencil (hζ : IsPrimitiveRoot ζ ℓ) {ξ : K}
    (hpow : ξ^b = 1) (hu : ∀ k, 0 < k → k < b → IsUnit (ξ^k-1))
    (hD : repairWindowDegree ℓ m ≤ b) : Nonempty (PrimeRepairPencil ℓ m b hζ) := by
  obtain ⟨L,hdeg,hL⟩ := exists_fixed_width_matrix_roots hpow hu
    (fun β => countPredictor hζ β (repairWindowLower ℓ m) (repairWindowDegree ℓ m))
    (fun β => (countPredictor_totalDegree hζ β _ _).trans hD)
  choose A₀ A hstage using fun β => exists_queryPencil_coefficients hζ (L β) (hdeg β)
  exact ⟨⟨L, A₀, A, hstage, hL⟩⟩

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCyclotomicRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable {R : Type*} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]

/-- The explicit finite free ring used for all lengths of one repair template. -/
noncomputable abbrev PrimeRepairExtension (ζ : R) (ℓ m : ℕ) :=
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

/-- The construction uses only relations preserved under base change. -/
theorem exists_primeRepairEnvironment_of_sum [Nontrivial R] {ζ : R} (hp : IsUnit (ℓ : R))
    (hpow : ζ ^ ℓ = 1) (hsum : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0) (m : ℕ) :
    Nonempty (PrimeRepairEnvironment ζ ℓ m) := by
  let a := primeRepairExtensionExponent ℓ m
  let b := countPencilOrder ℓ m
  let k := Nat.clog ℓ (max 2 (repairWindowDegree ℓ m))
  let W := primePredictorRows ℓ m b
  let E := PrimeRepairExtension ζ ℓ m
  let : Nontrivial E := primeCyclotomicExtension_nontrivial ζ a
  let : NeZero b := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hk : k ≤ a+1 := (le_max_left _ _).trans (Nat.le_succ a)
  have hW : W ≤ ℓ ^ (a + 1) :=
    (Nat.clog_le_iff_le_pow (Fact.out : ℓ.Prime).one_lt).mp
      ((le_max_right _ _).trans (Nat.le_succ a))
  obtain ⟨hξ, hξu⟩ := primeCyclotomicRoot_power_data a k hk hp hpow hsum
  obtain ⟨hz,hu⟩ := primeCyclotomicRoot_power_data a 1 (Nat.succ_le_succ (Nat.zero_le a)) hp hpow hsum
  have hζ : IsPrimitiveRoot (algebraMap R E ζ) ℓ := by
    simpa only [Nat.add_one_sub_one, primeCyclotomicRoot_pow, pow_one] using hz
  have hunit : ∀ i, 0 < i → i < ℓ → IsUnit ((algebraMap R E ζ) ^ i - 1) := by
    simpa only [Nat.add_one_sub_one, primeCyclotomicRoot_pow, pow_one] using hu
  have hℓ : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hb := (le_max_right 2 (repairWindowDegree ℓ m)).trans (countPencilOrder_bounds hℓ m).1
  obtain ⟨pencil⟩ := exists_primeRepairPencil (b := b) hζ hξ.pow_eq_one hξu hb
  have hr : IsUnit (ℓ : E) := by simpa using hp.map (algebraMap R E)
  exact ⟨⟨hζ, PrimeSpectrumOrthogonal.of_unit_sub hζ hunit, ↑hr.unit⁻¹,
    by simp, pencil, _, primeCyclotomicNodes_pairwise_of_sum a hp hpow hsum hW⟩⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointLabel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Split the residual of a local endpoint into active quotient coordinates
and the same spectators used in `primeCommonQueryChart`. -/
noncomputable def endpointLabelResidual (j : J) :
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
noncomputable def endpointCurryRows {I : Type*} :
    ((C × I → L) × (C × I → L)) ≃ EndpointDigitPairs C I L :=
  (Equiv.curry C I L).prodCongr (Equiv.curry C I L)

section Label

variable {ℓ : ℕ} [Fact ℓ.Prime] [AddCommGroup E] [Module (ZMod ℓ) E]
variable {p q : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
variable (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H)

/-- The j-independent input array chart along both copies of H in all columns.
For a destination use its perpendicular summation space in place of H. -/
noncomputable def endpointLabelFiberChart :
    (((C → H) × (C → H)) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) ≃
      ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) :=
  let e := endpointAuxPairedAddChart P.split.toAddEquiv Q.split.toAddEquiv
  (endpointAuxAddChart e).toEquiv.trans endpointCurryRows.symm

variable [Fintype C] [Fintype U]

/-- The auxiliary part of the chirp in local endpoint coordinates. -/
noncomputable def endpointLabelAuxExponent
    (i : ((C → H) × (C → H)) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) : ZMod ℓ :=
  ∑ c, ∑ u, P.split (i.1.1 c, i.2.2.1 c) u * Q.split (i.1.2 c, i.2.2.2 c) u

/-- The distinguished part of the chirp depends only on the residual. -/
noncomputable def endpointLabelDistExponent (j : J) (d : EndpointDigitPairs C J (ZMod ℓ)) : ZMod ℓ :=
  ∑ c, d.1 c j * d.2 c j

/-- The self-pairing in common coordinates splits into a j-independent local
chirp and a distinguished chirp which can be placed in the bridge. -/
theorem endpointLabelFiberChart_self (j : J) (B : LinearMap.BilinForm (ZMod ℓ) E)
    (hpq : ∀ x y, B x y = (p x).1 * (q y).1 + ∑ i, (p x).2 i * (q y).2 i)
    (i : ((C → H) × (C → H)) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) :
    let z := primeCommonQueryChart j (primeCommonLabelMap p) (primeCommonLabelMap q)
      (endpointLabelFiberChart P Q i)
    (∑ c, B (z.1.1 c) (z.1.2 c)) =
      endpointLabelAuxExponent P Q i + endpointLabelDistExponent j i.2.1 := by
  rcases i with ⟨h,s⟩
  change (∑ c, B (p.symm (s.1.1 c j, P.split (h.1 c, s.2.1 c)))
    (q.symm (s.1.2 c j, Q.split (h.2 c, s.2.2 c)))) = _
  simp only [hpq, LinearEquiv.apply_symm_apply, Finset.sum_add_distrib]
  exact add_comm _ _

end Label
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointLabelCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
noncomputable def endpointLabelBasisRows :
    EndpointDigitPairs C I (ZMod ℓ) ≃ ((C → H) × (C → H)) :=
  let e := Equiv.piCongrRight (fun _ : C => b.symm.toEquiv)
  e.prodCongr e

/-- The full array chart with digit coordinates for the summed vector. -/
noncomputable def endpointLabelCoordinateChart :
    (EndpointDigitPairs C I (ZMod ℓ) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) ≃
      ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) :=
  ((endpointLabelBasisRows b).prodCongr (Equiv.refl _)).trans (endpointLabelFiberChart P Q)

/-- Using the standard finite basis yields exactly `finrank H` transformed
axes in each half and column. -/
noncomputable def endpointLabelFinChart [FiniteDimensional (ZMod ℓ) E] :=
  endpointLabelCoordinateChart (C := C) (J := J) P Q (Module.finBasis (ZMod ℓ) H).equivFun

variable [Fintype C] [Fintype U]

/-- The j-independent chirp in the ordinary digit coordinates of the summed
vectors. -/
noncomputable def endpointLabelCoordinateAux
    (i : EndpointDigitPairs C I (ZMod ℓ) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) : ZMod ℓ :=
  endpointLabelAuxExponent P Q (endpointLabelBasisRows b i.1, i.2)

/-- Self-pairing of the physical vectors separated into the shared auxiliary
phase and the query-dependent residual phase. -/
theorem endpointLabelCoordinateChart_self (j : J) (B : LinearMap.BilinForm (ZMod ℓ) E)
    (hpq : ∀ x y, B x y = (p x).1 * (q y).1 + ∑ i, (p x).2 i * (q y).2 i)
    (i : EndpointDigitPairs C I (ZMod ℓ) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) :
    let z := primeCommonQueryChart j (primeCommonLabelMap p) (primeCommonLabelMap q)
      (endpointLabelCoordinateChart P Q b i)
    (∑ c, B (z.1.1 c) (z.1.2 c)) =
      endpointLabelCoordinateAux P Q b i + endpointLabelDistExponent j i.2.1 :=
  endpointLabelFiberChart_self P Q j B hpq (endpointLabelBasisRows b i.1,i.2)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectanglePairing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- The subspace generated by the target vectors of a rectangle. -/
noncomputable def targetSpan (R : BitRectangle L b) : Submodule (ZMod ℓ) (Fin G.D → ZMod ℓ) :=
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- Select the first or the second ordinary half. -/
noncomputable def halfChart (v : BitLabel L b) (second : Bool) : G.Space ≃ₗ[ZMod ℓ] ZMod ℓ × G.AuxSpace :=
  if second then (G.labelCharts v).second else (G.labelCharts v).first

theorem halfChart_coordinate (v : BitLabel L b) (second : Bool) (x : G.Space) :
    (G.halfChart v second x).1 = G.form (G.vector v) x := by
  cases second
  · exact ((G.labelCharts v).coordinate x).1
  · exact ((G.labelCharts v).coordinate x).2

/-- Local input coset coordinates, with the target span in the auxiliary axes. -/
noncomputable def sourceSlice (R : BitRectangle L b) (hd : ¬ℓ ∣ bitCutDistance R.1) {v : BitLabel L b}
    (hv : v ∈ bitSources R) (second : Bool) : AuxiliarySlice (G.halfChart v second) (G.targetSpan R) :=
  auxiliarySlice _ _ fun x hx =>
    (G.halfChart_coordinate v second x).trans (G.targetSpan_le_sourceKer R hd hv hx)

/-- Transposed output coset coordinates, with the annihilator in the auxiliary axes. -/
noncomputable def targetSlice (R : BitRectangle L b) {w : BitLabel L b} (hw : w ∈ bitTargets R)
    (second : Bool) : AuxiliarySlice (G.halfChart w second) ((G.targetSpan R).orthogonalBilin G.form) :=
  auxiliarySlice _ _ fun x hx =>
    (G.halfChart_coordinate w second x).trans (G.orthogonal_targetSpan_le_targetKer R hw hx)

/-- Common coordinates for the source and transposed target of a rectangle. -/
structure SharedCharts (R : BitRectangle L b) where
  c : ℕ
  primal : G.Space ≃ₗ[ZMod ℓ] (Fin (finrank (ZMod ℓ) (G.targetSpan R)) → ZMod ℓ) × (Fin c → ZMod ℓ)
  dual : G.Space ≃ₗ[ZMod ℓ] (Fin (finrank (ZMod ℓ) (G.targetSpan R)) → ZMod ℓ) × (Fin c → ZMod ℓ)
  dim_eq : finrank (ZMod ℓ) (G.targetSpan R) + c = G.D
  mem_primal (x) : x ∈ G.targetSpan R ↔ (primal x).2 = 0
  mem_dual (x) : x ∈ (G.targetSpan R).orthogonalBilin G.form ↔ (dual x).1 = 0
  pair (x s) : G.form x s = (∑ i, (primal x).1 i * (dual s).1 i) + ∑ i, (primal x).2 i * (dual s).2 i

/-- A shared basis and its dual realize both partial transform blocks. -/
noncomputable def sharedCharts (R : BitRectangle L b) : G.SharedCharts R := Classical.choice <| by
  obtain ⟨c,e,e',hc,hH,hP,hB⟩ :=
    exists_primeEndpointDualCharts G.form G.nondegenerate G.symm (G.targetSpan R)
  exact ⟨⟨c,e,e',by simpa using hc,hH,hP,hB⟩⟩

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointColumnPairs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
noncomputable abbrev EndpointLabelResidualIndex (C J L R₁ R₂ : Type*) :=
  EndpointDigitPairs C J L × ((C → R₁) × (C → R₂))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointPairCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
noncomputable def endpointPairFourier (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) :
    Matrix (PrimeCommonPair ℓ f h) (PrimeCommonPair ℓ f h) K :=
  fun q x => digitPhase hζ (↑(a⁻¹) *
    ∑ c, ∑ i, (x.1 c i * q.1 c i + x.2 c i * q.2 c i))

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable abbrev Residual (J : Type) (f : ℕ) (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) :=
  EndpointDigitPairs (Fin f) J (ZMod ℓ) × ((Fin f → P.C) × (Fin f → Q.C))

noncomputable def auxPhase (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H)
    (i : PrimeCommonPair ℓ f (Module.finrank (ZMod ℓ) H) × Residual J f P Q) : K :=
  digitPhase hζ (-↑(a⁻¹) * endpointLabelCoordinateAux P Q (Module.finBasis (ZMod ℓ) H).equivFun i)

/-- The initial endpoint, with its physical-to-chart permutation and input chirp. -/
noncomputable def primeSourceEndpoint (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C] :=
  let e := endpointLabelFinChart (C := Fin f) (J := J) P Q
  Matrix.reindex e e (endpointPartial (endpointPairFourier (f := f) (h := Module.finrank (ZMod ℓ) H) hζ a) (Residual J f P Q) *
    Matrix.diagonal (auxPhase (f := f) (J := J) hζ a P Q))

/-- The final endpoint, with the auxiliary chirp on the output coordinates. -/
noncomputable def primeTargetEndpoint (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleCharged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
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

/-- The positions and letters recorded by a charged rectangle. -/
noncomputable abbrev ChargedRectangle (L b t : ℕ) :=
  (j : Fin (t+1)) × (S : ChargedSupport L j.val) × (↥S.val → BitLetter b)

variable {L b t : ℕ}

/-- Both endpoints of a charged rectangle carry the same restriction. -/
noncomputable def chargedEndpoint (R : ChargedRectangle L b t) : Set (BitLabel L b) :=
  {v | ∀ i : R.2.1.val, R.2.2 i = v i.val}

noncomputable def agreePositions (v w : BitLabel L b) : Finset (Fin L) :=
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleCounts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cardinality and incidence bounds for charged rectangles -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Classical

variable {L b : ℕ}

/-- A support of size at most `t` admits at most `(2^b)^t` common restrictions. -/
theorem card_chargedRectangle_le (L b t : ℕ) :
    Fintype.card (ChargedRectangle L b t) ≤ 2^L * (2^b)^t := by
  classical
  calc
    _ = ∑ j : Fin (t+1), ∑ S : ChargedSupport L j.val,
        Fintype.card (S.val → BitLetter b) := by simp only [ChargedRectangle, Fintype.card_sigma]
    _ ≤ ∑ j : Fin (t+1), ∑ _S : ChargedSupport L j.val, (2^b)^t := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro S _
      have hS := (Finset.mem_powersetCard.mp S.property).2
      simpa [BitLetter, hS] using Nat.pow_le_pow_right (by positivity : 0 < 2^b) (Nat.le_of_lt_succ j.isLt)
    _ = Fintype.card ((j : Fin (t+1)) × ChargedSupport L j.val) * (2^b)^t := by
      simp [Fintype.card_sigma, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_chargedSupports_le L t)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleWeights
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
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

/-- A free bit rectangle has a single exact Hamming distance, nonzero modulo `ℓ`. -/
noncomputable abbrev FreeBitRectangle (ℓ L b : ℕ) := {R : BitRectangle L b // ¬ℓ ∣ bitCutDistance R.1}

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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleSystem
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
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

namespace PrimeRectangleSystem

variable {K : Type*} [CommRing K] {ℓ L b : ℕ} [Fact ℓ.Prime] (S : PrimeRectangleSystem K ℓ L b)

/-- The distinguished direction at each label has unit norm. -/
theorem norm_one (v : BitLabel L b) : ∑ i, S.a i * S.d v i * S.d v i = 1 := by
  rw [S.gram, routingGram_self]

/-- There is at least one common coordinate. -/
theorem dimension_pos : 0 < S.D := by
  by_contra! h
  have hn := S.norm_one (fun _ _ => false)
  have : IsEmpty (Fin S.D) := isEmpty_iff.mpr fun i => by have := i.isLt; omega
  simp at hn

end PrimeRectangleSystem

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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleTransfer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Use the routing system's diagonal Gram realization in the endpoint charts. -/
noncomputable def PrimeRectangleSystem.geometry {K : Type*} [CommRing K] {ℓ L b : ℕ} [Fact ℓ.Prime]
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
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.SynchronizedPadding.tensorMatrix_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Zero padding for the synchronized product of cyclic-axis transforms.
The occupied coordinates on axis `i` are the left summand of `A i ⊕ B i`.
On its complement each local transform is the identity, as in the
exact-restoration construction in the integer multiplication algorithm. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Finset Matrix

variable {ι R : Type*} {A : ι → Type*} (B : ι → Type*)

/-- Store an array at the occupied addresses and write zero at the other addresses. -/
noncomputable def zeroExtend [Zero R] (f : (∀ i, A i) → R) : (∀ i, A i ⊕ B i) → R :=
  Function.extend (occupied B) f (fun _ ↦ 0)

theorem tensorMatrix_conjTranspose [Fintype ι] [CommMonoid R] [StarMul R]
    (U : ∀ i, Matrix (A i) (A i) R) :
    (tensorMatrix U)ᴴ = tensorMatrix (fun i ↦ (U i)ᴴ) := by
  ext x y
  simp [tensorMatrix, conjTranspose_apply, star_prod]

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLayerTensor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of simultaneous layers on disjoint address blocks

Each layer applies one local matrix per block. Multiplying the full layers in order
performs the local matrix product independently on each block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Matrix Finset

variable {ι R : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [CommSemiring R]

variable [∀ i, DecidableEq (A i)]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- Simultaneous independent block permutations form the coordinatewise
permutation of all addresses. -/
theorem tensorMatrix_blockPerm (e : ∀ i, Equiv.Perm (A i)) :
    tensorMatrix (R := R) (fun i ↦ (e i).toPEquiv.toMatrix) =
      (Equiv.piCongrRight e).toPEquiv.toMatrix := by
  ext x y
  by_cases h : (Equiv.piCongrRight e) x = y
  · subst y
    simp [tensorMatrix, PEquiv.toMatrix_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change e i (x i) ≠ y i at hi
    rw [PEquiv.toMatrix_apply, ite_eq_right (by simpa using h)]
    apply prod_eq_zero (mem_univ i)
    change (e i).toPEquiv.toMatrix (α := R) (x i) (y i) = 0
    simp [PEquiv.toMatrix_apply, hi]

/-- The word is listed in matrix multiplication order, so its last matrix
acts first on the input. Local words can contain identity padding. -/
theorem tensorMatrix_list_prod (layers : List (∀ i, Matrix (A i) (A i) R)) :
    tensorMatrix (fun i ↦ (layers.map (fun layer ↦ layer i)).prod) =
      (layers.map tensorMatrix).prod := by
  induction layers with
  | nil => simp
  | cons layer layers ih =>
    simp only [List.map_cons, List.prod_cons, tensorMatrix_mul, ih]

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedNorm
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Euclidean norm preservation for the full padded product transform. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Matrix Finset WithLp

variable {I : Type*} [Fintype I] [DecidableEq I]

section Tensor

variable {ι : Type*} {A B : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem tensorMatrix_unitary (U : ∀ i, Matrix (A i) (A i) ℂ) (h : ∀ i, (U i)ᴴ * U i = 1) :
    (tensorMatrix U)ᴴ * tensorMatrix U = 1 := by
  simp only [tensorMatrix_conjTranspose, ← tensorMatrix_mul, h, tensorMatrix_one]

variable [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- A padded product of unitary axis matrices is itself unitary on the full box,
including inputs supported on unused cells. -/
theorem tensorMatrix_axisPadding_unitary (U : ∀ i, Matrix (A i) (A i) ℂ) (h : ∀ i, (U i)ᴴ * U i = 1) :
    let P := tensorMatrix (fun i ↦ axisPadding (b := B i) (U i))
    Pᴴ * P = 1 := by
  apply tensorMatrix_unitary
  intro i
  simp [axisPadding, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_one, h]

end Tensor

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecovery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery on the padded product of cyclic axes

Instantiate the fixed-point error analysis with the exact padded residue-box transform.
On valid addresses, nearest-integer recovery then returns the integer cyclic convolution.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open SynchronizedPadding Matrix WithLp
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) [∀ i, NeZero (a i)]

/-- The transform of the manuscript on its full padded address set as a Euclidean isometry. -/
noncomputable def paddedIsometry : EuclideanSpace ℂ (PaddedBox a b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (PaddedBox a b) :=
  matrixIsometry _ (tensorMatrix_axisPadding_unitary (B := fun i => Fin (b i))
    (fun i => axisMatrix (a i)) (fun i => axisMatrix_unitary (a i)))

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridRecover
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading integral coefficients out of fixed-point records

The signed-magnitude calculation adds a dyadic offset to twice the magnitude
and drops the low bits. This works at zero fractional precision too.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

noncomputable def roundedWord (i : Tally × Word) : Word :=
  let numer := Bits.add (false :: i.2, fill false i.1 ++ [true])
  (cutLists (() :: i.1, numer)).2

/-- Decode the real coordinate, round its magnitude and retain its sign. -/
noncomputable def readCoefficient (i : Tally × Dusk.Pair) : Grid.S :=
  let x := Grid.pull i.2.1
  (x.1, roundedWord (i.1, x.2))

/-- Produce exactly the requested number of little-endian coefficient bits.
The two rulers specify the fractional precision and the output width. -/
noncomputable def readCoefficientWord (i : Dusk.Pair × (Tally × Tally)) : Word :=
  Bits.resize (i.2.2, (readCoefficient (i.2.1, i.1)).2)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLayers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.SynchronizedLayers.ScheduleProgram.readBlock_serialize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized layers for independent address blocks

A round takes one pending operation from each local program. It reserves a
permutation, a phase diagonal, and a Walsh slot, so the round has the same
shape regardless of which of these operations each block needs next.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers

variable {ι : Type*} {Op : ι → Type*}

variable (kind : ∀ i, Op i → Kind)

theorem schedule_executes {n : ℕ} (word : ∀ i, List (Op i)) (hn : ∀ i, (word i).length ≤ n)
    (i : ι) : (schedule kind n word).filterMap (fun l => l.action i) = word i := by
  rw [schedule_filterMap, List.take_of_length_le (hn i)]

/-- Identity on an idle block, and the given local action on an active block. -/
noncomputable def applyLayer {M : ι → Type*} [∀ i, One (M i)] (eval : ∀ i, Op i → M i)
    (l : Layer Op kind) (i : ι) : M i := ((l.action i).map (eval i)).getD 1

theorem prod_with_idles {M : ι → Type*} [∀ i, Monoid (M i)] (eval : ∀ i, Op i → M i)
    (layers : List (Layer Op kind)) (i : ι) :
    (layers.map (fun l => applyLayer kind eval l i)).prod =
      ((layers.filterMap (fun l => l.action i)).map (eval i)).prod := by
  induction layers with
  | nil => rfl
  | cons l layers ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    cases he : l.action i <;> simp [applyLayer, he]

/-- Matrix products (or any monoid products) in every block survive scheduling. -/
theorem schedule_prod {M : ι → Type*} [∀ i, Monoid (M i)] (eval : ∀ i, Op i → M i)
    {n : ℕ} (word : ∀ i, List (Op i)) (hn : ∀ i, (word i).length ≤ n) (i : ι) :
    ((schedule kind n word).map (fun l => applyLayer kind eval l i)).prod =
      ((word i).map (eval i)).prod := by
  rw [prod_with_idles, schedule_executes kind word hn]

/-- Multiplying the scheduled global layers gives precisely the tensor of the
requested local transforms. The words here use matrix multiplication order. -/
theorem schedule_tensor {A : ι → Type*} {R : Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [CommSemiring R]
    (eval : ∀ i, Op i → Matrix (A i) (A i) R)
    {n : ℕ} (word : ∀ i, List (Op i)) (hn : ∀ i, (word i).length ≤ n) :
    ((schedule kind n word).map (fun l =>
        SynchronizedPadding.tensorMatrix (applyLayer kind eval l))).prod =
      SynchronizedPadding.tensorMatrix (fun i => ((word i).map (eval i)).prod) := by
  simp_rw [← schedule_prod kind eval word hn]
  have h := SynchronizedPadding.tensorMatrix_list_prod
    ((schedule kind n word).map (applyLayer kind eval))
  simpa only [List.map_map, Function.comp_def] using h.symm

end SynchronizedLayers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSelected
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh slot of a synchronized transform

Each participating block exposes its designated bit at the first coordinate.
The tensor of the local Walsh rounds is the normalized Walsh matrix on these
bits on every fiber of the spectator addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedSelected

open Finset Matrix SynchronizedPadding SynchronizedPair

noncomputable section

variable {ι : Type*} {A S : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (S i)] (active : Finset ι) (split : ∀ i, A i ≃ Fin 2 × S i)

/-- Local matrix of the slot, with the identity on an idle block. -/
noncomputable def block (i : ι) : Matrix (A i) (A i) ℂ :=
  if i ∈ active then of fun u v ↦
    if (split i u).2 = (split i v).2 then walsh (split i u).1 (split i v).1 else 0
  else 1

end
end SynchronizedSelected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAssembly
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global slots for synchronized short Fourier transforms

Parallel local Fourier words on disjoint blocks become a word of global
permutations, product phase diagonals, and selected-bit normalized Walsh
transforms. There are at most 24 global slots per layer of the longest
local word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedLayers SynchronizedPadding

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A S : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- The three allowed physical layer shapes in the synchronized transform. -/
inductive GlobalStage (address : ∀ i, A i ≃ Fin 2 × S i) :
    Matrix (∀ i, A i) (∀ i, A i) ℂ → Prop
  | permutation (p : ∀ i, Equiv.Perm (A i)) :
      GlobalStage address ((Equiv.piCongrRight p).toPEquiv.toMatrix : Matrix _ _ ℂ)
  | diagonal (d : ∀ i, A i → ℂ) (h : ∀ i x, ‖d i x‖ = 1) :
      GlobalStage address (Matrix.diagonal (fun x => ∏ i, d i (x i)))
  | walsh (active : Finset ι) :
      GlobalStage address (tensorMatrix (SynchronizedSelected.block active address))

noncomputable abbrev LocalScheduleLayer (A : ι → Type) :=
  Layer (fun i => Slot (A i)) (fun _ op => op.kind)

noncomputable def permutationOrId {X : Type} : Option (Slot X) → Equiv.Perm X
  | some (.permutation p) => p
  | _ => Equiv.refl X

noncomputable def phaseOrOne {X : Type} : Option (Slot X) → X → ℂ
  | some (.phase d _) => d
  | _ => fun _ => 1

theorem phaseOrOne_norm {X : Type} (o : Option (Slot X)) (x : X) : ‖phaseOrOne o x‖ = 1 := by
  cases o with
  | none => exact norm_one
  | some op =>
    cases op with
    | phase _ h => exact h _
    | permutation _ | walsh => exact norm_one

noncomputable section

noncomputable abbrev localMatrix (address : ∀ i, A i ≃ Fin 2 × S i) (l : LocalScheduleLayer A) :=
  applyLayer (fun _ op => op.kind) (fun i => Slot.matrix (address i)) l

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlocks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.SynchronizedBlocks.regroup_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The blocks of synchronized short transforms in the integer algorithm. Each
block consists of four consecutive axes, with up to three leftover axes added
to the last block. It has enough spectator fibers for borrowing. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBlocks

open Finset

/-- The padded spectator ranges of each active axis provide at least eight
independent fibers. -/
theorem spectatorFibers_ge_eight {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (j : Fin (d / 4)) (i : Fin (count j)) :
    8 ≤ ∏ t ∈ univ.erase i, 2 ^ w (axis j t) := by
  classical
  have ht : 3 ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have := (count_bounds j).1
    omega
  calc
    8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ (univ.erase i).card := Nat.pow_le_pow_right (by decide) ht
    _ = ∏ _t ∈ univ.erase i, 2 := by simp
    _ ≤ _ := prod_le_prod' fun t _ ↦ by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (hw (axis j t))

end SynchronizedBlocks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical address layout of the synchronized blocks

The regrouping of axes is a definitional interpretation of consecutive fields
of one address. The designated Walsh bit is the high bit of the first axis of
each block in the natural order (occupied residues followed by padding).
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBlocks

open Matrix Finset SynchronizedPadding

/-- A tensor of the block tensors is the original axis tensor in physical order. -/
theorem regroup_tensor {d : ℕ} (hd : 4 ≤ d) {A : Fin d → Type}
    (M : ∀ i, Matrix (A i) (A i) ℂ) :
    (tensorMatrix (fun j : Fin (d/4) => tensorMatrix (fun i : Fin (count j) => M (axis j i)))).submatrix
      (regroup hd A) (regroup hd A) = tensorMatrix M := by
  ext x y
  simp only [tensorMatrix, Matrix.submatrix_apply, Matrix.of_apply, regroup_apply]
  let w (i : Fin d) := M i (x i) (y i)
  exact (Fintype.prod_sigma (fun s : Σ j : Fin (d/4), Fin (count j) => w (axis s.1 s.2))).symm.trans
    ((coordinates hd).prod_comp w)

/-- At sufficiently large lengths the box has at least four axes. -/
theorem four_le_length {k L : ℕ} {box : List (ℕ × ℕ)} (h : BoxShape.Valid k L box)
    (hk : 3*L < k) : 4 ≤ box.length := by
  have hs := List.sum_le_card_nsmul (box.map Prod.fst) L (by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact (h.axisBounds _ hp).2.1)
  simp only [List.length_map, nsmul_eq_mul, h.widthSum] at hs
  change k ≤ box.length * L at hs
  by_contra! hlen
  have := Nat.mul_le_mul_right L (show box.length ≤ 3 by omega)
  omega

theorem three_width_lt {k : ℕ} (hk : 1024 ≤ k) : 3 * BoxScale.width k < k := by
  have hk' : 1 < k := by omega
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hk'
  unfold BoxScale.width
  by_cases hs : Nat.clog 2 k ≤ 10
  · omega
  · have h' := sixty_le_pow (j := (Nat.clog 2 k).pred) (by rw [Nat.pred_eq_sub_one]; omega)
    simp only [Nat.pred_eq_sub_one] at *
    omega

end SynchronizedBlocks

namespace ShortFourier

open Matrix SynchronizedBlocks

noncomputable section

variable {d : ℕ} {A : Fin d → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {S : Fin (d/4) → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

/-- View the allowed global layer on the ungrouped address fields. -/
noncomputable def BoxStage (hd : 4 ≤ d) (bits : ∀ j, BlockAddress A j ≃ Fin 2 × S j)
    (N : Matrix (∀ i, A i) (∀ i, A i) ℂ) : Prop :=
  ∃ M, GlobalStage bits M ∧ M.submatrix (regroup hd A) (regroup hd A) = N

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyLayer
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One normalized Walsh bit with a computed binary scaling constant -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

theorem walshNormalization : 2 * SynchronizedPair.w ^ 2 = 1 := by
  rw [SynchronizedPair.w, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

variable (ι : Type*) [Fintype ι]

/-- Exact normalized Walsh on the least significant bit. Each contiguous
pair of tape records is one fiber. -/
noncomputable def directWalsh : EuclideanSpace ℂ (ι × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool) where
  toFun x := WithLp.toLp 2 (fun j => (SynchronizedPair.w : ℂ) *
    butterflySum j.2 (x (j.1,false)) (x (j.1,true)))
  map_add' x y := by
    ext ⟨j,b⟩
    cases b <;> simp [butterflySum, PiLp.add_apply] <;> ring
  map_smul' z x := by
    ext ⟨j,b⟩
    cases b <;> simp [butterflySum, PiLp.smul_apply] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(SynchronizedPair.w : ℂ) * (x (i,false) - x (i,true))‖ ^ 2 +
        ‖(SynchronizedPair.w : ℂ) * (x (i,false) + x (i,true))‖ ^ 2 = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hp := parallelogram_law_with_norm ℂ (x (i,false)) (x (i,true))
    linear_combination SynchronizedPair.w^2 * hp +
      (‖x (i,false)‖^2 + ‖x (i,true)‖^2) * walshNormalization

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Borrowed coordinates for synchronized short Fourier transforms

Number the fibers through one short axis in tape order. A batch is a
consecutive interval of at most one eighth of the fibers. The formulas below
give disjoint locations for all primary and borrowed coordinates, including
for a short final batch. They operate on indices and require no search.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing

/-- Each fiber lies in its assigned batch's half-open interval. -/
theorem mem_batchOf {b : ℕ} (hb : 8 ≤ b) (i : Fin b) :
    first b (batchOf hb i) ≤ i.val ∧ i.val < first b (batchOf hb i) + size b (batchOf hb i) := by
  have hpos : 0 < b / 8 := by omega
  have hmod := Nat.mod_lt i.val hpos
  have hdiv := Nat.div_add_mod i.val (b / 8)
  have hi := i.isLt
  rw [Nat.mul_comm (b / 8)] at hdiv
  have hmin : min b (i.val / (b / 8) * (b / 8)) = i.val / (b / 8) * (b / 8) := by omega
  simp only [first, size, batchOf, hmin]
  omega

/-- A fiber in the interval belongs to this unique batch. -/
theorem batchOf_eq_of_mem {b : ℕ} (hb : 8 ≤ b) (i : Fin b) (j : Fin 15)
    (hl : first b j ≤ i.val) (hu : i.val < first b j + size b j) : batchOf hb i = j := by
  apply Fin.ext
  change i.val / (b / 8) = j.val
  have hi := i.isLt
  have hpos : 0 < b / 8 := by omega
  have hstart : j.val * (b / 8) < b := by
    by_contra! h
    simp [first, min_eq_left h] at hl
    omega
  have hs : first b j = j.val * (b / 8) := min_eq_right hstart.le
  have hv : size b j ≤ b / 8 := min_le_left _ _
  rw [Nat.div_eq_iff hpos]
  rw [hs] at hl hu
  exact ⟨hl, by omega⟩

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowedPass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Applying restored transforms on borrowed coordinates. Each batch may borrow
from earlier or later batches. The restored output on such a cell is its value
at entry to the current batch. This gives an exact full-fiber pass in 15 batches.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing

variable {a b r : ℕ} {R : Type*}

theorem active_batch (hb : 8 ≤ b) (j : Fin 15) (i : Fin (size b j)) :
    batchOf hb (activeFiber (batchFits b j) i) = j := by
  apply batchOf_eq_of_mem
  · change first b j ≤ first b j + i.val
    omega
  · exact Nat.add_lt_add_left i.isLt _

theorem exists_active (hb : 8 ≤ b) (i : Fin b) :
    ∃ p : Fin (size b (batchOf hb i)), activeFiber (batchFits b _) p = i := by
  obtain ⟨hlo, hhi⟩ := mem_batchOf hb i
  refine ⟨⟨i.val - first b (batchOf hb i), by omega⟩, Fin.ext ?_⟩
  change first b (batchOf hb i) + (i.val - first b (batchOf hb i)) = i.val
  omega

/-- Restrict an array to the indicated disjoint placements, apply independent
restored row operations, then write the results back. Cells outside all
placements retain their input values. -/
noncomputable def placedBatch (hr : 2*r ≤ 8*a) (j : Fin 15)
    (U : (Fin a → R) → Fin a → R) (x : Fin b × Fin a → R) : Fin b × Fin a → R :=
  let e := batchPlacement b j hr
  Function.extend e (fun p ↦ match p.2 with
    | Sum.inl t => U (fun u ↦ x (e (p.1, Sum.inl u))) t
    | Sum.inr t => x (e (p.1, Sum.inr t))) x

theorem placedBatch_apply (hb : 8 ≤ b) (hr : 2*r ≤ 8*a) (j : Fin 15)
    (U : (Fin a → R) → Fin a → R) (x : Fin b × Fin a → R) (i : Fin b) (t : Fin a) :
    placedBatch hr j U x (i, t) =
      if batchOf hb i = j then U (fun u ↦ x (i, u)) t else x (i, t) := by
  unfold placedBatch
  generalize he : batchPlacement b j hr = e
  by_cases hi : batchOf hb i = j
  · rw [ite_eq_left hi]
    have ht := exists_active hb i
    rw [hi] at ht
    obtain ⟨p, rfl⟩ := ht
    have he₁ (t' : Fin a) : e (p, Sum.inl t') = (activeFiber (batchFits b j) p, t') := he ▸ rfl
    rw [← he₁ t, e.injective.extend_apply]
    simp only [he₁]
  · rw [ite_eq_right hi]
    by_cases hmem : (i,t) ∈ Set.range e
    · obtain ⟨⟨p, c | c⟩, hp⟩ := hmem
      · have he₁ : e (p, Sum.inl c) = (activeFiber (batchFits b j) p, c) := he ▸ rfl
        have hf : activeFiber (batchFits b j) p = i := congrArg Prod.fst (he₁.symm.trans hp)
        exact (hi (hf ▸ active_batch hb j p)).elim
      · rw [← hp, e.injective.extend_apply]
    · exact Function.extend_apply' _ _ _ hmem

/-- Applying any sublist of distinct batches transforms each listed row once. -/
theorem fold_placedBatch (hb : 8 ≤ b) (hr : 2*r ≤ 8*a) (U : (Fin a → R) → Fin a → R)
    (x : Fin b × Fin a → R) (js : List (Fin 15)) (hn : js.Nodup) (i : Fin b) (t : Fin a) :
    js.foldr (placedBatch hr · U) x (i,t) =
      if batchOf hb i ∈ js then U (fun u ↦ x (i,u)) t else x (i,t) := by
  induction js generalizing t with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    rw [List.foldr_cons, placedBatch_apply hb]
    by_cases h : batchOf hb i = j
    · simp only [h, ite_true, if_true, List.mem_cons, true_or]
      congr 1
      funext u
      simpa [h, hj] using ih hjs u
    · simp [h, ih hjs]

/-- Running the fifteen physical batches completes the transform on every fiber. -/
theorem full_placedBatch (hb : 8 ≤ b) (hr : 2*r ≤ 8*a) (U : (Fin a → R) → Fin a → R)
    (x : Fin b × Fin a → R) :
    (List.finRange 15).foldr (placedBatch hr · U) x = fun p ↦ U (fun t ↦ x (p.1,t)) p.2 := by
  funext ⟨i,t⟩
  rw [fold_placedBatch hb hr U x _ (List.nodup_finRange _)]
  simp

section Matrix

open Matrix

/-- Apply an arbitrary short matrix on the placed workspace of each active
fiber. The matrix may mix primary and borrowed coordinates. -/
noncomputable def placedMatrix (hr : 2*r ≤ 8*a) (j : Fin 15)
    (V : Matrix (Fin a ⊕ Fin (2*r-a)) (Fin a ⊕ Fin (2*r-a)) ℂ)
    (x : Fin b × Fin a → ℂ) : Fin b × Fin a → ℂ :=
  let e := batchPlacement b j hr
  Function.extend e (fun p ↦ (V *ᵥ (fun t ↦ x (e (p.1, t)))) p.2) x

/-- A matrix that restores the complement agrees, on each physical batch,
with a transform of the primary cells and exact return of all borrowed values. -/
theorem placedMatrix_extend (hr : 2*r ≤ 8*a) (j : Fin 15) (U : Matrix (Fin a) (Fin a) ℂ) :
    placedMatrix (b := b) hr j (ShortFourier.extend (rowInclusion a (2*r-a)) U) =
      placedBatch hr j (U *ᵥ ·) := by
  funext x
  rw [extend_rowInclusion]
  unfold placedMatrix placedBatch
  apply congrArg (fun f ↦ Function.extend (batchPlacement b j hr) f x)
  funext ⟨p, t⟩
  cases t <;> simp [fromBlocks_mulVec, Function.comp_def]

/-- The full batch schedule with a proved restored short matrix realizes the
specified matrix on every physical fiber, even when borrowed cells contain
earlier results. -/
theorem full_placedMatrix (hb : 8 ≤ b) (hr : 2*r ≤ 8*a)
    {V : Matrix (Fin a ⊕ Fin (2*r-a)) (Fin a ⊕ Fin (2*r-a)) ℂ}
    (U : Matrix (Fin a) (Fin a) ℂ) (h : V = ShortFourier.extend (rowInclusion a (2*r-a)) U)
    (x : Fin b × Fin a → ℂ) :
    (List.finRange 15).foldr (placedMatrix hr · V) x = fun p ↦ (U *ᵥ (fun t ↦ x (p.1,t))) p.2 := by
  rw [h]
  simp only [placedMatrix_extend]
  exact full_placedBatch hb hr _ x

end Matrix

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedDilation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dilation of the short chirp convolution

Take a forward Fourier transform in the first half of the ambient array,
apply one two-coordinate dilation per frequency, then undo that transform.
Its compression to the first half is precisely the scaled circulant.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix ComplexConjugate
open scoped Matrix
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`th inl and inr coordinates form a single pair with diagonal entry `z i`. -/
noncomputable def dilation (z : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let d := fun i => dilationOffDiagonal (z i)
  fromBlocks (diagonal z) (diagonal d) (diagonal d) (diagonal fun i => -conj (z i))

theorem dilation_isometry (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (dilation z)ᴴ * dilation z = 1 := by
  have hoff (i : ι) : dilationOffDiagonal (z i) ^ 2 = 1 - (‖z i‖ : ℂ)^2 := by
    have hr := mul_self_le_mul_self (norm_nonneg (z i)) (hz i)
    have h : 0 ≤ 1 - ‖z i‖^2 := by nlinarith
    unfold dilationOffDiagonal
    exact_mod_cast Real.sq_sqrt h
  have hs (i : ι) : star (dilationOffDiagonal (z i)) = dilationOffDiagonal (z i) := by
    simp [dilationOffDiagonal]
  rw [dilation, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> apply Matrix.ext <;> intro i j <;> by_cases h : i = j
  all_goals try { simp [h, one_apply] }
  all_goals subst j
  all_goals (simp [hs] <;> ring_nf)
  · rw [hoff, Complex.conj_mul']
    ring
  · rw [hoff, Complex.mul_conj']
    ring

/-- Conjugate the local pairs by the Fourier transform on the occupied half. -/
noncomputable def dilatedConvolution (F : Matrix ι ι ℂ) (z : ι → ℂ) :=
  (firstHalf F)ᴴ * dilation z * firstHalf F

theorem dilatedConvolution_isometry (F : Matrix ι ι ℂ) (hF : Fᴴ * F = 1)
    (hF' : F * Fᴴ = 1) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (dilatedConvolution F z)ᴴ * dilatedConvolution F z = 1 := by
  have h' : firstHalf F * (firstHalf F)ᴴ = 1 := by
    simp [firstHalf, fromBlocks_conjTranspose, fromBlocks_multiply, hF']
  simp only [dilatedConvolution, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (firstHalf F) (firstHalf F)ᴴ, h', Matrix.one_mul,
    ← Matrix.mul_assoc (dilation z)ᴴ (dilation z), dilation_isometry z hz,
    firstHalf_isometry F hF]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] [Fintype κ] in
theorem compress_dilatedConvolution (F : Matrix ι ι ℂ) (E : Matrix ι κ ℂ) (z : ι → ℂ) :
    (firstHalfInclusion E)ᴴ * dilatedConvolution F z * firstHalfInclusion E =
      Eᴴ * (Fᴴ * diagonal z * F) * E := by
  simp [dilatedConvolution, firstHalf, dilation, firstHalfInclusion,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_assoc]


/-- The two chirp diagonals are applied only on the active fiber before and after
the unitary dilation. -/
noncomputable def chirpDilation (F : Matrix ι ι ℂ) (z : ι → ℂ) (E : Matrix ι κ ℂ)
    (L R : Matrix κ κ ℂ) :=
  let A := firstHalfInclusion E
  extend A L * dilatedConvolution F z * extend A R

theorem chirpDilation_isometry (F : Matrix ι ι ℂ) (z : ι → ℂ) (E : Matrix ι κ ℂ)
    (L R : Matrix κ κ ℂ) (hF : Fᴴ * F = 1) (hF' : F * Fᴴ = 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hE : Eᴴ * E = 1) (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1) :
    (chirpDilation F z E L R)ᴴ * chirpDilation F z E L R = 1 := by
  let A := firstHalfInclusion E
  have hA := firstHalfInclusion_isometry E hE
  change (extend A L * dilatedConvolution F z * extend A R)ᴴ * (extend A L * dilatedConvolution F z * extend A R) = 1
  simp only [conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (extend A L)ᴴ (extend A L), extend_isometry A L hA hL,
    Matrix.one_mul, ← Matrix.mul_assoc (dilatedConvolution F z)ᴴ (dilatedConvolution F z),
    dilatedConvolution_isometry F hF hF' z hz, extend_isometry A R hA hR]

theorem compress_chirpDilation (F : Matrix ι ι ℂ) (z : ι → ℂ) (E : Matrix ι κ ℂ)
    (L R : Matrix κ κ ℂ) (hE : Eᴴ * E = 1) :
    (firstHalfInclusion E)ᴴ * chirpDilation F z E L R * firstHalfInclusion E =
      L * (Eᴴ * (Fᴴ * diagonal z * F) * E) * R := by
  let A := firstHalfInclusion E
  have hA := firstHalfInclusion_isometry E hE
  have hleft : Aᴴ * extend A L = L * Aᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, extend_adjoint]
      using congrArg Matrix.conjTranspose (extend_on_fiber A hA Lᴴ)
  change Aᴴ * (extend A L * dilatedConvolution F z * extend A R) * A = _
  calc
    _ = (Aᴴ * extend A L) * dilatedConvolution F z * (extend A R * A) := by simp only [Matrix.mul_assoc]
    _ = L * (Aᴴ * dilatedConvolution F z * A) * R := by
      rw [hleft, extend_on_fiber A hA]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [compress_dilatedConvolution]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPaddedChirp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The first Bluestein compression

The long circulant is the zero extension of the short quadratic chirp. If
`2a - 1 ≤ r`, no two signed differences of occupied coordinates collide.
The compression to the first `a` coordinates, between the two chirp phase
diagonals, gives the exact positive-sign normalized Fourier matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset
open scoped Matrix

noncomputable section

/-- Push the signed difference kernel into its cyclic array of length `r`.
An unoccupied residue receives zero by the empty sum. -/
noncomputable def paddedKernel (a r : ℕ) (t : Fin r) : ℂ :=
  ∑ h ∈ Ioo (-(a : ℤ)) (a : ℤ),
    if h % (r : ℤ) = t.val then
      (Real.sqrt a : ℂ)⁻¹ * phase (-((h : ℝ)^2) / (2 * a)) else 0

/-- The long circulant evaluated at two occupied positions has the signed
integer difference prescribed by the short transform. -/
theorem paddedKernel_sub {a r : ℕ} (hr : 2*a-1 ≤ r) (har : a ≤ r) (i j : Fin a) :
    paddedKernel a r ((i.castLE har) - (j.castLE har)) =
      (Real.sqrt a : ℂ)⁻¹ * phase (-(((i.val : ℤ) - j.val : ℤ) : ℝ)^2 / (2*a)) := by
  let d : ℤ := i.val - (j.val : ℤ)
  have hd : d ∈ Ioo (-(a : ℤ)) (a : ℤ) := by
    have := i.isLt
    have := j.isLt
    simp only [mem_Ioo, d]
    omega
  have hmod : (((i.castLE har - j.castLE har).val : ℤ)) = d % r := val_sub_emod _ _
  rw [paddedKernel, Finset.sum_eq_single d]
  · simp [hmod, d]
  · intro h hh hne
    apply ite_eq_right
    rw [hmod]
    exact fun eq => hne (window_mod_injective hr hh hd eq)
  · exact fun h => (h hd).elim

/-- Exact normalized Bluestein transform, with a cyclic zero-padded kernel
and the physical restriction to the first coordinates. -/
theorem normalizedFourier_padded {a r : ℕ} (ha : 0 < a) (hr : 2*a-1 ≤ r) :
    let f := Fin.castLE (show a ≤ r by omega)
    bluesteinDiagonal a * (circulant (paddedKernel a r)).submatrix f f * bluesteinDiagonal a =
      normalizedFourier a := by
  dsimp only
  ext i j
  simp only [bluesteinDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.submatrix_apply, circulant_apply, normalizedFourier]
  rw [paddedKernel_sub hr]
  push_cast
  rw [show ∀ A B C s : ℂ, A * (s * B) * C = s * ((A * B) * C) by intros; ring,
    ← phase_add, ← phase_add]
  congr 2
  field_simp
  ring

theorem bluesteinDiagonal_isometry (a : ℕ) :
    (bluesteinDiagonal a)ᴴ * bluesteinDiagonal a = 1 := by
  rw [bluesteinDiagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change (starRingEnd ℂ) (phase _) * phase _ = 1
  rw [phase_conj]
  exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPaddedSymbol
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier multipliers of the padded Bluestein convolution

Each signed offset contributes to exactly one cyclic bin. Reduction modulo the
padded length leaves its phase unchanged at each integer Fourier frequency.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Finset Matrix

theorem phase_chirp (x : ℝ) : phase x = Chirp.phase x := by
  unfold phase Chirp.phase
  push_cast
  congr 1
  ring

theorem phase_emod_ratio {r : ℕ} [NeZero r] (j : ℕ) (h : ℤ) :
    phase ((j : ℝ) * ((h % (r : ℤ) : ℤ) : ℝ) / r) =
      phase ((j : ℝ) / r * h) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [show (j : ℝ) * ((h % (r : ℤ) : ℤ) : ℝ) / r =
          (j : ℝ) / r * h - (((j : ℤ) * (h / r) : ℤ) : ℝ) by
        rw [Int.emod_def]
        push_cast
        field_simp, phase_sub, phase_int, div_one]

/-- Folding finitely many signed samples into residues commutes with summing
against a discrete cyclic character. Collisions of signed offsets are permitted. -/
theorem folded_spectrum {r : ℕ} [NeZero r] (s : Finset ℤ) (v : ℤ → ℂ) (ξ : Fin r) :
    (∑ t : Fin r, (∑ h ∈ s, if h % (r : ℤ) = (t.val : ℤ) then v h else 0) *
          phase ((ξ.val : ℝ) * t.val / r)) =
      ∑ h ∈ s, v h * phase ((ξ.val : ℝ) / r * h) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have hr : 0 < (r : ℤ) := by exact_mod_cast NeZero.pos r
  have h₀ := Int.emod_nonneg h hr.ne'
  have h₁ := Int.emod_lt_of_pos h hr
  let t : Fin r := ⟨(h % (r : ℤ)).toNat, by omega⟩
  have ht : (t.val : ℤ) = h % r := Int.toNat_of_nonneg h₀
  rw [sum_eq_single t]
  · rw [ite_eq_left ht.symm]
    congr 1
    have hcast : (t.val : ℝ) = ((h % (r : ℤ) : ℤ) : ℝ) := by exact_mod_cast ht
    rw [hcast, phase_emod_ratio]
  · intro u _ hut
    have hu : h % (r : ℤ) ≠ (u.val : ℤ) := by
      intro he
      apply hut
      exact Fin.ext (by omega)
    rw [ite_eq_right hu, zero_mul]
  · simp

/-- The table diagonalizing the padded chirp consists of the bounded Bluestein
multipliers, with the frequency evaluated in turns per padded coordinate. -/
theorem paddedKernel_spectrum (a r : ℕ) [NeZero r] (ξ : Fin r) :
    circulantSpectrum (paddedKernel a r) ξ =
      Chirp.bluesteinMultiplier a ((ξ.val : ℝ) / r) := by
  unfold circulantSpectrum paddedKernel
  rw [folded_spectrum]
  simp only [Chirp.bluesteinMultiplier, Finset.mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_assoc, ← phase_add, phase_chirp]

/-- Applying the multiplier table between the padded forward Fourier
transform and its adjoint implements the convolution for every input. -/
theorem paddedKernel_fourier_sandwich (a r : ℕ) [NeZero r] :
    (normalizedFourier r)ᴴ *
      Matrix.diagonal (fun ξ : Fin r => Chirp.bluesteinMultiplier a ((ξ.val : ℝ) / r)) *
      normalizedFourier r = Matrix.circulant (paddedKernel a r) := by
  have hs := circulant_spectral_diagonal (paddedKernel a r)
  simp_rw [funext (paddedKernel_spectrum a r)] at hs
  rw [← hs]
  have hU : (normalizedFourier r)ᴴ * normalizedFourier r = 1 :=
    (normalizedFourier_unitary (a := r)).1
  calc
    _ = ((normalizedFourier r)ᴴ * normalizedFourier r) * Matrix.circulant (paddedKernel a r) *
        ((normalizedFourier r)ᴴ * normalizedFourier r) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- The complete short Fourier matrix as the compression of the padded
Fourier multiplier circuit with the two chirp phase diagonals. -/
theorem bluestein_fourier_sandwich {a r : ℕ} [NeZero r] (ha : 0 < a)
    (hr : 2*a-1 ≤ r) :
    let E := firstCoords (show a ≤ r by omega)
    bluesteinDiagonal a * (Eᴴ * ((normalizedFourier r)ᴴ *
      diagonal (fun ξ : Fin r => Chirp.bluesteinMultiplier a ((ξ.val : ℝ) / r)) *
      normalizedFourier r) * E) * bluesteinDiagonal a = normalizedFourier a := by
  dsimp only
  rw [paddedKernel_fourier_sandwich, firstCoords_compression]
  exact normalizedFourier_padded ha hr

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRestoreCircuit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact restored circuit from a compressed short transform

The two reflection factors are unitary on all borrowed coordinates. Thus the
amplified operator and its adjoint can be used to extend the local transform by
the identity on the ambient complement.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedRestoration

open Matrix ShortFourier
open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Restore a positive-sign Fourier transform using the three explicit chirp
tables. The only input circuit requirement is a unitary with the stated
calibrated compression to the occupied coordinates. -/
theorem restore_short_fourier {a : ℕ} [NeZero a] (E : Matrix m (Fin a) ℂ)
    (V : Matrix m m ℂ) (j : ℕ) (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1)
    (hc : Eᴴ * V * E = Real.sin (Real.pi / (4 * (j : ℝ) + 2)) • normalizedFourier a) :
    extend E (diagonal fun t : Fin a => chirp a t.val) * (amplifiedCircuit E V j)ᴴ *
      extend E (diagonal (chirpSpectrum a)) * amplifiedCircuit E V j *
      extend E (diagonal fun t : Fin a => chirp a (-(t.val : ℤ))) =
        extend E (normalizedFourier a) := by
  have hU : (normalizedFourier a)ᴴ * normalizedFourier a = 1 :=
    (normalizedFourier_unitary (a := a)).1
  apply exact_restored_circuit E V _ _ _ _ j hE hV hU hc
  have hd : (normalizedFourier a)ᴴ * diagonal (chirpSpectrum a) * normalizedFourier a =
      chirpCirculant a := by
    rw [← chirp_spectral_diagonal]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (normalizedFourier a)ᴴ (normalizedFourier a),
      hU, Matrix.one_mul, Matrix.mul_one]
  rw [hd, ← normalizedFourier_factorization (NeZero.pos a)]

end SynchronizedRestoration

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedShortTransform
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A short Fourier transform on borrowed coordinates

The circuit below uses the explicit bounded chirp multipliers on the padded
length, a two-coordinate unitary per frequency, and exactly 64 reflection
rounds. Its matrix is the desired normalized transform on the occupied
coordinates, extended by identity on all the borrowed coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedRestoration
open scoped Matrix

noncomputable section

/-- Dilated, compressed chirp transform before amplitude amplification. -/
noncomputable def shortDilation {a r : ℕ} (har : a ≤ r) :=
  chirpDilation (normalizedFourier r) (calibratedMultiplier a r)
    (firstCoords har) (bluesteinDiagonal a) (bluesteinDiagonal a)

theorem shortDilation_isometry {a r : ℕ} [NeZero r] (ha : 0 < a) (har : a ≤ r) :
    (shortDilation har)ᴴ * shortDilation har = 1 := by
  apply chirpDilation_isometry
  · exact (normalizedFourier_unitary (a := r)).1
  · exact (normalizedFourier_unitary (a := r)).2
  · intro i
    exact (calibratedMultiplier_lt_half ha i).le.trans (by norm_num)
  · exact firstCoords_isometry _
  · exact bluesteinDiagonal_isometry _
  · exact bluesteinDiagonal_isometry _

theorem shortDilation_compression {a r : ℕ} [NeZero r] (ha : 0 < a) (hr : 2*a-1 ≤ r)
    (har : a ≤ r) :
    (activeFiber har)ᴴ * shortDilation har * activeFiber har =
      Real.sin (Real.pi / 258) • normalizedFourier a := by
  have hs : diagonal (calibratedMultiplier a r) =
      Real.sin (Real.pi / 258) • diagonal (fun ξ : Fin r =>
        Chirp.bluesteinMultiplier a ((ξ.val : ℝ) / r)) := by
    rw [← Matrix.diagonal_smul]
    rfl
  rw [activeFiber, shortDilation, compress_chirpDilation _ _ _ _ _ (firstCoords_isometry har), hs]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [bluestein_fourier_sandwich ha hr]

/-- The actual short-transform circuit. The input can contain arbitrary data on
the borrowed coordinates, even from a previous transform batch. -/
noncomputable def restoredShortTransform {a r : ℕ} [NeZero a] (har : a ≤ r) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  let E := activeFiber har
  let B := amplifiedCircuit E (shortDilation har) 64
  extend E (diagonal fun t : Fin a => chirp a t.val) * Bᴴ *
    extend E (diagonal (chirpSpectrum a)) * B *
    extend E (diagonal fun t : Fin a => chirp a (-(t.val : ℤ)))

/-- The unconditional matrix identity for one short transform, valid for every
positive occupied size and padded size satisfying the no-collision condition. -/
theorem restoredShortTransform_eq {a r : ℕ} [NeZero a] [NeZero r] (hr : 2*a-1 ≤ r)
    (har : a ≤ r) :
    restoredShortTransform har = extend (activeFiber har) (normalizedFourier a) := by
  apply restore_short_fourier
  · exact firstHalfInclusion_isometry _ (firstCoords_isometry har)
  · exact shortDilation_isometry (NeZero.pos a) har
  · norm_num only [Nat.cast_ofNat, show (4 : ℝ)*64 + 2 = 258 by norm_num]
    exact shortDilation_compression (NeZero.pos a) hr har

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAuxiliaryLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout of a restored Fourier batch

Bluestein's dilation has two halves of length `r`. The batch placement uses a
primary fiber of size `a` and a separate list of borrowed slots. Both layouts
assign the same underlying flat indices to the occupied coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing
noncomputable section

theorem auxiliaryLayout_inl {a r : ℕ} (har : a ≤ r) (j : Fin a) :
    auxiliaryLayout har (Sum.inl (Fin.castLE har j)) = Sum.inl j := by
  apply finSumFinEquiv.injective
  simp [auxiliaryLayout, Fin.ext_iff]

theorem auxiliaryLayout_inclusion {a r : ℕ} (har : a ≤ r) :
    (activeFiber har).submatrix (auxiliaryLayout har).symm id = rowInclusion a (2*r-a) := by
  ext i j
  simp only [submatrix_apply, id_eq, activeFiber_entry, rowInclusion_entry]
  simp only [Equiv.symm_apply_eq, auxiliaryLayout_inl]

/-- In the batch layout the explicit restored short-transform circuit is the
occupied matrix with an exact identity block on the borrowed slots. -/
theorem auxiliaryLayout_extend {a r : ℕ} (har : a ≤ r) (U : Matrix (Fin a) (Fin a) ℂ) :
    (extend (activeFiber har) U).submatrix (auxiliaryLayout har).symm (auxiliaryLayout har).symm =
      extend (rowInclusion a (2*r-a)) U := by
  rw [extend_submatrix, auxiliaryLayout_inclusion]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFiberWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A bounded primitive word for an axis fiber pass in a full padded block.
The placement acts only in primary coordinates of the physical axis, even
when the short restored circuit temporarily needs more coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing SynchronizedPadding

noncomputable section

variable {a b c r : ℕ}

/-- Apply a whole local circuit to the same disjoint batch of fibers. -/
theorem batchMatrix_list_prod (hr : 2*r ≤ 8*a) (j : Fin 15)
    (w : List (Matrix (Local a r) (Local a r) ℂ)) :
    batchMatrix (b := b) (c := c) hr j w.prod = (w.map (batchMatrix hr j)).prod :=
  map_list_prod (placeHom (batchCells (c := c) (b := b) hr j)) w

noncomputable def restrict (x : Cell a b c → ℂ) : Fin b × Fin a → ℂ := x ∘ primary a b c

theorem batchMatrix_restrict (hr : 2*r ≤ 8*a) (j : Fin 15) (M : Matrix (Local a r) (Local a r) ℂ)
    (x : Cell a b c → ℂ) :
    restrict (batchMatrix hr j M *ᵥ x) = placedMatrix hr j M (restrict x) := by
  funext p
  set e₁ := batchPlacement b j hr
  set e₂ := batchCells (c := c) (b := b) hr j
  have hx (s : Fin (size b j)) (t : Local a r) : e₂ (t,s) = primary a b c (e₁ (s,t)) := rfl
  change (placeHom e₂ M *ᵥ x) (primary a b c p) = _
  rw [placeHom_mulVec]
  unfold placedMatrix
  rw [show batchPlacement b j hr = e₁ from rfl]
  by_cases h : p ∈ Set.range e₁
  · obtain ⟨⟨s,t⟩,rfl⟩ := h
    rw [← hx, e₂.injective.extend_apply, e₁.injective.extend_apply]
    simp only [hx, restrict, Function.comp_def]
  · have h' : primary a b c p ∉ Set.range e₂ := by
      rintro ⟨⟨t,s⟩, hp⟩
      exact h ⟨(s,t), (primary a b c).injective (hx s t ▸ hp)⟩
    rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h']
    rfl

theorem batchMatrix_spare (hr : 2*r ≤ 8*a) (j : Fin 15) (M : Matrix (Local a r) (Local a r) ℂ)
    (x : Cell a b c → ℂ) (i : Fin b) (t : Fin c) :
    (batchMatrix hr j M *ᵥ x) (i, .inr t) = x (i, .inr t) := by
  rw [batchMatrix, placeHom_mulVec, Function.extend_apply']
  rintro ⟨⟨u,s⟩,h⟩
  have hh : Sum.inl ((batchPlacement b j hr (s,u)).2) = (Sum.inr t : Fin a ⊕ Fin c) := congrArg Prod.snd h
  exact Sum.inl_ne_inr hh

noncomputable def fiberMatrix (b : ℕ) (U : Matrix (Fin a) (Fin a) ℂ) :
    Matrix (Cell a b c) (Cell a b c) ℂ :=
  (blockDiagonal fun _ : Fin b ↦ axisPadding (b := Fin c) U).submatrix Prod.swap Prod.swap

theorem fiberMatrix_mulVec (U : Matrix (Fin a) (Fin a) ℂ) (x : Cell a b c → ℂ) (p : Cell a b c) :
    (fiberMatrix b U *ᵥ x) p = (axisPadding U *ᵥ fun t ↦ x (p.1,t)) p.2 := by
  change ((blockDiagonal fun _ : Fin b ↦ axisPadding U).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..) *ᵥ x) p = _
  rw [submatrix_mulVec_equiv]
  exact copies_apply _ _ _

theorem batch_prod_apply (hr : 2*r ≤ 8*a) (M : Matrix (Local a r) (Local a r) ℂ)
    (js : List (Fin 15)) (x : Cell a b c → ℂ) :
    let y := (js.map fun j ↦ batchMatrix hr j M).prod *ᵥ x
    restrict y = js.foldr (placedMatrix hr · M) (restrict x) ∧
      ∀ i (t : Fin c), y (i, .inr t) = x (i, .inr t) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, List.foldr_cons]
    exact ⟨(batchMatrix_restrict ..).trans (congrArg _ ih.1), fun i t ↦
      (batchMatrix_spare ..).trans (ih.2 i t)⟩

/-- All fifteen batches implement one fiber pass on the padded block. -/
theorem fiberMatrix_eq_batches (hb : 8 ≤ b) (hr : 2*r ≤ 8*a)
    (U : Matrix (Fin a) (Fin a) ℂ) :
    fiberMatrix (c := c) b U = ((List.finRange 15).map fun j ↦
      batchMatrix hr j (extend (rowInclusion a (2*r-a)) U)).prod := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨hocc,hsp⟩ := batch_prod_apply hr (extend (rowInclusion a (2*r-a)) U) (List.finRange 15) x
  rw [full_placedMatrix hb hr U rfl] at hocc
  funext ⟨i, t⟩
  rw [fiberMatrix_mulVec, axisPadding, fromBlocks_mulVec]
  cases t with
  | inl t => simpa [restrict, primary, Function.comp_def] using (congrFun hocc (i,t)).symm
  | inr t => simpa using (hsp i t).symm

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Successive transforms of the individual axes of one small block. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset SynchronizedPadding ResidueFourier

noncomputable section

variable {m : ℕ} {A : Fin m → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

omit [∀ i, Fintype (A i)] in
theorem atAxis_apply (U : ∀ i, Matrix (A i) (A i) ℂ) (j : Fin m)
    (x y : ∀ i, A i) :
    tensorMatrix (atAxis U j) x y =
      if (fun k : {i // i ≠ j} ↦ x k.val) = (fun k : {i // i ≠ j} ↦ y k.val)
      then U j (x j) (y j) else 0 := by
  classical
  change (∏ i : Fin m, (atAxis U j i) (x i) (y i)) = _
  split_ifs with ho
  · rw [prod_eq_single j]
    · simp [atAxis]
    · intro i _ hij
      have hxy := congrFun ho ⟨i,hij⟩
      simpa [atAxis, Function.update_of_ne hij, Matrix.one_apply] using hxy
    · simp
  · obtain ⟨⟨i,hij⟩,hi⟩ := Function.ne_iff.mp ho
    apply prod_eq_zero (mem_univ i)
    simp [atAxis, Function.update_of_ne hij, hi]

variable (a c : Fin m → ℕ) [∀ i, NeZero (a i)]

theorem padded_eq (j : Fin m) (x y : BlockAxis a c j) :
    let f := (ZMod.finEquiv (a j)).symm.sumCongr (Equiv.refl (Fin (c j)))
    axisPadding (normalizedFourier (a j)) (f x) (f y) = axisPadding (axisMatrix (a j)) x y := by
  cases x <;> cases y <;> simp [axisPadding, normalizedFourier_axisMatrix, submatrix_apply]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalized radix-two stage word

Each dyadic Fourier transform in the chirp dilation uses the radix-two
identity from the fixed-tape multiplier. Normalization is absorbed in the
individual Walsh butterflies. The only change of output layout is bit
reversal.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.Radix

open IntegerMultiplication IntegerMultiplication.Axon IntegerMultiplication.Net
open IntegerMultiplication.Net.Walsh SynchronizedPair Matrix

noncomputable section

variable {k : ℕ}

/-- Expose a distinguished bit and collect the spectator address bits. -/
noncomputable abbrev splitBit (i : Fin k) : Face k ≃ Fin 2 × ({j : Fin k // j ≠ i} → Fin 2) :=
  Equiv.funSplitAt i (Fin 2)

theorem walsh_entry (a b : Walsh.B) :
    (w : ℂ) * (Walsh.F a b : ℂ) = walsh a b := by
  rcases bit_value a with rfl | rfl <;> rcases bit_value b with rfl | rfl <;>
    norm_num [Walsh.F, walsh, Matrix.of_apply] <;> rfl

theorem normalize_pow (k : ℕ) :
    (w : ℂ) ^ k = (Real.sqrt (2 ^ k : ℕ) : ℂ)⁻¹ := by
  have h : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  push_cast
  rw [h]
  simp [w]

end

end ShortFourier.Radix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowedPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase and reflection layers on the borrowed workspace

The short fiber occupies the first `a` cells of the first half of the
workspace. Both reflection signs and all three outer chirp diagonals are
full phase tables, with explicit entries on every borrowed cell.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset
open scoped Matrix

theorem fiberEntries_inside {a r : ℕ} (har : a ≤ r) (d : Fin a → ℂ) (z : ℂ) (i : Fin a) :
    fiberEntries d z (place har i) = d i := by
  simp [place, fiberEntries]

theorem fiberEntries_outside {a r : ℕ} (har : a ≤ r) (d : Fin a → ℂ) (z : ℂ)
    (x : Fin r ⊕ Fin r) (hx : x ∉ Set.range (place har)) : fiberEntries d z x = z := by
  cases x with
  | inr j => rfl
  | inl j =>
    have hja : ¬j.val < a := fun hj => hx ⟨⟨j.val,hj⟩,rfl⟩
    simp [fiberEntries, hja]

/-- Extending a diagonal by zero writes the supplied entry at each active
cell and zero at every other cell. -/
theorem active_weighted {a r : ℕ} (har : a ≤ r) (d : Fin a → ℂ) :
    activeFiber har * diagonal d * (activeFiber har)ᴴ = diagonal (fiberEntries d 0) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, active_entry]
  by_cases hx : x ∈ Set.range (place har)
  · obtain ⟨j, rfl⟩ := hx
    rw [sum_eq_single j]
    · by_cases hy : place har j = y
      · subst y
        simp [fiberEntries_inside]
      · simp [hy, Ne.symm hy]
    · intro b _ hb
      have hne : place har j ≠ place har b := fun h =>
        hb (Fin.ext (congrArg Fin.val (Sum.inl.inj h)).symm)
      simp [hne]
    · simp
  · have hne (j : Fin a) : x ≠ place har j := fun h => hx ⟨j,h.symm⟩
    simp [hne, Matrix.diagonal_apply, fiberEntries_outside har _ _ _ hx]

/-- The exact table is read on the first `a` addresses, and all remaining
addresses receive the identity phase. -/
theorem extend_active_diagonal {a r : ℕ} (har : a ≤ r) (d : Fin a → ℂ) :
    extend (activeFiber har) (diagonal d) = diagonal (fiberEntries d 1) := by
  have shift : diagonal d - 1 = diagonal (fun j => d j - 1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [extend, shift, active_weighted, ← Matrix.diagonal_one, Matrix.diagonal_add]
  apply congrArg
  funext x
  by_cases hx : x ∈ Set.range (place har)
  · obtain ⟨j, rfl⟩ := hx
    simp [fiberEntries_inside]
  · simp [fiberEntries_outside har _ _ _ hx]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedDilationPairs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three synchronized Walsh rounds for a dilation layer

In a pair of equally sized halves, the first coordinate of a product address
selects the half and the second coordinate labels a frequency. In this layout
the dilation is block diagonal over frequencies and all of its Walsh layers
are the same unconditional Walsh on the half bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPair

variable {ι : Type*}

variable [DecidableEq ι]

theorem dilation_blocks (z : ι → ℂ) :
    (dilation z).submatrix dilationAddress.symm dilationAddress.symm =
      blockDiagonal (fun i => pair (z i)) := by
  ext ⟨b, i⟩ ⟨c, j⟩
  fin_cases b <;> fin_cases c <;>
    simp [dilation, dilationAddress, SynchronizedPair.pair, dilationOffDiagonal,
      blockDiagonal_apply, diagonal_apply]

/-- All paired frequencies use the same bit and the same normalized Walsh. -/
noncomputable def halfWalsh : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := blockDiagonal fun _ => walsh

theorem table_diag (u v : ℂ) :
    SynchronizedPair.diag u v = diagonal (twoPhase u v) := by
  ext b c
  fin_cases b <;> fin_cases c <;> simp [SynchronizedPair.diag, twoPhase]

variable [Fintype ι]

/-- The three phase tables have closed formulas in the original dilation multipliers. -/
theorem dilation_explicit_threeWalsh (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1 / 2) :
    (dilation z).submatrix dilationAddress.symm dilationAddress.symm =
      halfWalsh * diagonal (dilationPhase z 0 1) * halfWalsh * diagonal (dilationPhase z 2 3) *
        halfWalsh * diagonal (dilationPhase z 4 5) := by
  rw [dilation_blocks]
  have heq (i : ι) : pair (z i) =
      walsh * SynchronizedPair.diag (dilationTable (z i) 0) (dilationTable (z i) 1) *
      walsh * SynchronizedPair.diag (dilationTable (z i) 2) (dilationTable (z i) 3) *
      walsh * SynchronizedPair.diag (dilationTable (z i) 4) (dilationTable (z i) 5) :=
    (pair_eq_table (hz i)).2
  simp only [heq, table_diag, Matrix.blockDiagonal_mul, Matrix.blockDiagonal_diagonal, halfWalsh]
  rfl

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedShortAxis
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform finite-layer bound for an arbitrary short axis -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

theorem paddedLog_le (a : ℕ) : paddedLog a ≤ Nat.clog 2 a + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have := Nat.le_pow_clog (b := 2) (by decide) a
  omega

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized short transforms on the actual integer multiplication box

On a valid box of at least four axes, the padded cyclic Fourier operator and
its adjoint each have exactly the three global layer shapes of the manuscript.
For the box constructed by trial division, their depth is bounded by an
absolute constant times one plus the binary logarithm of the address width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPadding SynchronizedBlocks

noncomputable section

variable {d : ℕ} {A : Fin d → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {S : Fin (d/4) → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

/-- Matrix acting on the entire physical padded residue box. -/
noncomputable def paddedFourier (box : List (ℕ × ℕ)) [∀ i, NeZero (BoxFin.modulus box i)] :
    Matrix (∀ i, BoxAxis box i) (∀ i, BoxAxis box i) ℂ :=
  tensorMatrix fun i => axisPadding (b := Fin (BoxFin.padding box i)) (ResidueFourier.axisMatrix (BoxFin.modulus box i))

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedStageUnitary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unitarity of every global layer

This gives the norm-one gain needed for finite-precision error propagation
at every layer boundary of a synchronized short transform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPair SynchronizedPadding

theorem walsh_self_adjoint : walshᴴ = walsh := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [walsh, conjTranspose_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A S : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Every exact global layer is unitary, including a Walsh slot with no active blocks. -/
theorem GlobalStage.unitary {bits : ∀ i, A i ≃ Fin 2 × S i}
    {M : Matrix (∀ i, A i) (∀ i, A i) ℂ} (hM : GlobalStage bits M) : Mᴴ * M = 1 := by
  classical
  cases hM with
  | permutation p => exact unitary_permutation _
  | diagonal d h =>
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    change Matrix.diagonal _ = Matrix.diagonal _
    congr 1
    funext x
    change star (∏ i, d i (x i)) * (∏ i, d i (x i)) = 1
    rw [Complex.star_def, Complex.conj_mul', norm_prod]
    simp [h]
  | walsh active =>
    have hu (i : ι) : (SynchronizedSelected.block active bits i)ᴴ *
        SynchronizedSelected.block active bits i = 1 := by
      by_cases hi : i ∈ active
      · have h : SynchronizedSelected.block active bits i =
            (blockDiagonal (fun _ : S i => SynchronizedPair.walsh)).submatrix (bits i) (bits i) := by
          ext x y
          simp [SynchronizedSelected.block, hi, blockDiagonal_apply]
        rw [h]
        apply unitary_submatrix
        rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
        simp_rw [walsh_self_adjoint, walsh_sq]
        exact blockDiagonal_one
      · simp [SynchronizedSelected.block, hi]
    rw [tensorMatrix_conjTranspose, ← tensorMatrix_mul]
    simp_rw [hu]
    exact tensorMatrix_one

/-- Reading the same stage in flat physical address order preserves its unitarity. -/
theorem BoxStage.unitary {d : ℕ} {A : Fin d → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {T : Fin (d/4) → Type} [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
    {hd : 4 ≤ d} {bits : ∀ j, SynchronizedBlocks.BlockAddress A j ≃ Fin 2 × T j}
    {M : Matrix (∀ i, A i) (∀ i, A i) ℂ} (hM : BoxStage hd bits M) : Mᴴ * M = 1 := by
  obtain ⟨N, hn, rfl⟩ := hM
  exact unitary_submatrix N hn.unitary _

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a large-input multiplication program to every positive width

The width comparison is one linear scan. On each of the finitely many short widths,
the ordinary exact product command has bounded time and stack height.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space.BoundedTask

open IntegerMultiplication Code

/-- Dispatch on an already encoded Boolean tag. Both branches operate on the
same payload and return to the same continuation. -/
theorem control {I : Type*} (tag : I → Bool) {t s : I → ℕ} {src dst : I → Tree}
    (hfalse : BoundedTask (fun i : {i // tag i = false} => t i.val) (fun i => s i.val)
      (fun i => src i.val) (fun i => dst i.val))
    (htrue : BoundedTask (fun i : {i // tag i = true} => t i.val) (fun i => s i.val)
      (fun i => src i.val) (fun i => dst i.val)) :
    BoundedTask t (fun i => s i + (src i).count) (fun i => .fork (.atom (tag i)) (src i)) dst := by
  obtain ⟨c,C,hc⟩ := hfalse
  obtain ⟨d,D,hd⟩ := htrue
  refine ⟨decodeBit c d,C+D+10,?_⟩
  intro i env r base hr
  let z := s i + (src i).count
  have cap : DeckCap (base + (C+D+10)*(z+1)) (pile 0 (.fork (.atom (tag i)) (src i)) r) := by
    apply (DeckCap.pile hr _ _).mono
    dsimp [Tree.count,z]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have inc (k : ℕ) (hk : k ≤ C+D) : k*(s i+1) ≤ (C+D+10)*(z+1) :=
    Nat.mul_le_mul (by omega) (by dsimp [z]; omega)
  have done (k : ℕ) (hk : k ≤ C+D) (cmd : Cmd)
      (run : BoundedFits env cmd (pile 0 (src i) r) (pile 0 (dst i) r)
        (k*(t i+1)) (base+k*(s i+1)) (k*(s i+1)))
      (sel : (bif tag i then d else c) = cmd) :
      BoundedFits env (decodeBit c d) (pile 0 (.fork (.atom (tag i)) (src i)) r)
        (pile 0 (dst i) r) ((C+D+10)*(t i+1))
        (base+(C+D+10)*(z+1)) ((C+D+10)*(z+1)) := by
    have run' := run.mono le_rfl (Nat.add_le_add_left (inc k hk) base) (inc k hk)
    rw [← sel] at run'
    apply (BoundedFits.decodeBit run' cap (Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)))).mono _ le_rfl le_rfl
    have bound := Nat.mul_le_mul_right (t i + 1) hk
    rw [Nat.add_mul (C+D) 10]
    omega
  cases eq : tag i with
  | false => exact done C (by omega) _ (hc ⟨i,eq⟩ env r base hr) (by simp [eq])
  | true => exact done D (by omega) _ (hd ⟨i,eq⟩ env r base hr) (by simp [eq])

end Space.BoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpAccumulator
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing scaled sums of quantized roots

The chirp table setup uses one common dyadic denominator for the root records.
The numerator of their sum is formed exactly on signed binary words. Multiplying
both components by the integer numerator of the reciprocal square root leaves
all rounding until the output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Sum the marked real and imaginary components separately, then scale each by
the same nonnegative binary integer. The output components have unrestricted width. -/
noncomputable def scaledRootWords (x : Word × List Dusk.Pair) : Grid.Coef :=
  let rs := x.2.map Grid.disp
  let c := Brief.register x.1
  (Brief.times (c, Brief.wave (rs.map Prod.fst)),
   Brief.times (c, Brief.wave (rs.map Prod.snd)))

/-- Truncate both signed components after the entire exact accumulation. -/
noncomputable def shiftedRootWords (x : Tally × Word × List Dusk.Pair) : Grid.Coef :=
  Grid.rest (x.1, scaledRootWords x.2)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedHalfTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit phase and Walsh matrices in the doubled physical layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix
open scoped Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The fixed Walsh stage on the half selector, leaving the frequency unchanged. -/
noncomputable def physicalHalfWalsh : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  halfWalsh.submatrix dilationAddress dilationAddress

theorem physical_dilation (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1/2) :
    dilation z = physicalHalfWalsh * diagonal (physicalDilationPhase z 0 1) *
      physicalHalfWalsh * diagonal (physicalDilationPhase z 2 3) *
      physicalHalfWalsh * diagonal (physicalDilationPhase z 4 5) := by
  let t := @dilationAddress ι
  have h := congrArg (reindexRingEquiv ℂ t.symm) (dilation_explicit_threeWalsh z hz)
  simp only [map_mul] at h
  have hleft : reindexRingEquiv ℂ t.symm ((dilation z).submatrix t.symm t.symm) = dilation z := by
    ext x y
    change dilation z (t.symm (t x)) (t.symm (t y)) = _
    simp
  rw [hleft] at h
  have hd (i j : Fin 6) : reindexRingEquiv ℂ t.symm (diagonal (dilationPhase z i j)) =
      diagonal (physicalDilationPhase z i j) :=
    submatrix_diagonal_equiv _ t
  rw [hd, hd, hd] at h
  exact h

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLowerSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact action of the expanded, physically encoded slot list -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication.Code Matrix
open scoped Matrix
noncomputable section

variable {a k : ℕ} [NeZero a]

/-- A phase lookup outside an internal radix bit range defaults to the identity. -/
noncomputable def bitLookup (arg : ℕ) (f : Fin k → Matrix (Ambient k) (Ambient k) ℂ) : Matrix (Ambient k) (Ambient k) ℂ :=
  if h : arg < k then f ⟨arg,h⟩ else 1

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients actually addressed by the expanded short-axis word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication Matrix ChirpTable
open scoped Matrix
noncomputable section
variable {a k : ℕ} [NeZero a]

omit [NeZero a] in
theorem negative_reflection_table (har : a ≤ 2^k) :
    1 - (2 : ℝ) • (activeFiber har * (activeFiber har)ᴴ) =
      diagonal (fiberEntries (fun _ : Fin a => -1) 1) := by
  rw [← extend_active_diagonal har]
  have hneg : (diagonal (fun _ : Fin a => (-1 : ℂ)) : Matrix (Fin a) (Fin a) ℂ) = -1 := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_neg]
  rw [extend, hneg, sub_eq_add_neg (-1 : Matrix (Fin a) (Fin a) ℂ) 1]
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, two_smul]
  abel

omit [NeZero a] in
theorem positive_reflection_table (har : a ≤ 2^k) :
    (2 : ℝ) • (activeFiber har * (activeFiber har)ᴴ) - 1 =
      diagonal (fiberEntries (fun _ : Fin a => 1) (-1)) := by
  rw [← neg_sub, negative_reflection_table, Matrix.diagonal_neg]
  apply congrArg
  funext x
  cases x with
  | inl j => by_cases h : j.val < a <;> simp [fiberEntries, h]
  | inr j => simp [fiberEntries]

theorem bitLookup_diag (arg : ℕ) (f : Fin k → Ambient k → ℂ) :
    bitLookup arg (fun i => diagonal (f i)) = diagonal (bitPhase arg f) := by
  by_cases h : arg < k
  · simp [bitLookup, bitPhase, h]
  · simp only [bitLookup, dite_eq_right h]
    rw [show bitPhase arg f = fun _ => 1 by funext x; simp [bitPhase,h], Matrix.diagonal_one]

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical coefficient selection for the compiled local Fourier word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry Dusk Grid ShortFourier ChirpTable AxisWord

noncomputable def SlotQuery.address (q : SlotQuery) : Ambient q.width :=
  bif q.half then Sum.inr q.rank else Sum.inl q.rank

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relocating each physical batch to explicit spectator-fiber numbers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix Finset SynchronizedPadding ResidueFourier

noncomputable section

variable {m : ℕ} (a c : Fin m → ℕ) [∀ i, NeZero (a i)]

variable (spectator : ∀ j, Spectators a c j ≃ Fin (Fintype.card (Spectators a c j)))

theorem axisPass_eq (j : Fin m) :
    (fiberMatrix (c := c j) (Fintype.card (Spectators a c j)) (normalizedFourier (a j))).submatrix
      (axisLayout a c spectator j) (axisLayout a c spectator j) =
    tensorMatrix (atAxis (fun i => axisPadding (b := Fin (c i)) (axisMatrix (a i))) j) := by
  ext x y
  rw [atAxis_apply]
  simp only [fiberMatrix, Matrix.submatrix_apply, Prod.swap, blockDiagonal_apply, axisLayout,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.piSplitAt_apply,
    Prod.map_apply, Equiv.apply_eq_iff_eq]
  exact congrArg (fun z : ℂ => if (fun s : {i // i ≠ j} => x s.val) =
    (fun s : {i // i ≠ j} => y s.val) then z else 0) (padded_eq a c j (x j) (y j))

/-- The product of all axis passes in their actual tape order computes the block transform. -/
theorem axisPass_prod :
    ((List.finRange m).map (fun j =>
      (fiberMatrix (c := c j) (Fintype.card (Spectators a c j)) (normalizedFourier (a j))).submatrix
        (axisLayout a c spectator j) (axisLayout a c spectator j))).prod =
    tensorMatrix (fun i => axisPadding (b := Fin (c i)) (axisMatrix (a i))) := by
  let U := fun i : Fin m => axisPadding (b := Fin (c i)) (axisMatrix (a i))
  have H (l : List (Fin m)) (hn : l.Nodup) : (l.map (fun j => tensorMatrix (atAxis U j))).prod =
      tensorMatrix (fun i => if i ∈ l then U i else 1) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
      rw [List.map_cons, List.prod_cons, ih hl, ← tensorMatrix_mul]
      congr 1
      funext i
      by_cases hij : i = j
      · subst i; simp [atAxis, hj]
      · simp [atAxis, hij]
  simp_rw [axisPass_eq]
  simpa [U] using H (List.finRange m) (List.nodup_finRange _)

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.routingCode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of routed opcodes on the physical half selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open Matrix SynchronizedLayers SynchronizedPair IntegerMultiplication.Code
open scoped Matrix
noncomputable section

variable {k a : ℕ} [NeZero a]

theorem orient_matrix {A S : Type} [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] (e : A ≃ Fin 2 × S) (s : Slot A) (b : Bool) :
    (orient s b).matrix e = if b then (s.matrix e)ᴴ else s.matrix e := by
  cases b
  · rfl
  · simp only [orient, ite_true, if_true]
    cases s with
    | phase d h => exact (diagonal_conjTranspose d).symm
    | permutation p =>
      ext i j
      simp only [Slot.matrix, conjTranspose_apply, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_some_iff, Equiv.symm_apply_eq]
      split_ifs <;> simp_all [eq_comm]
    | walsh =>
      have hw : walshᴴ = walsh := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [walsh, conjTranspose_apply]
      simp [Slot.matrix, conjTranspose_submatrix, blockDiagonal_conjTranspose, hw]

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global stages of the generated schedule

When the instructions actually occurring in a block are phases, permutations
and fixed-bit Walsh transforms, each encoded row acts by the corresponding
physical global stage.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

open IntegerMultiplication.Code ShortFourier SynchronizedPadding

variable {X : Type} {n : ℕ} {A S : Fin n → Type}
  [∀ i, DecidableEq (A i)]
  [∀ i, DecidableEq (S i)]

/-- The global operator represented by one row of optional local instructions. -/
noncomputable def rowMatrix (eval : ∀ i : Fin n, X → Matrix (A i) (A i) ℂ) (r : Row X) :=
  tensorMatrix (fun i => ((readBlock r i.val).map (eval i)).getD 1)

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a lowered instruction from the prepared physical block word

A direct descriptor acts on its placed phase or permutation. The eight
microinstructions of a placed butterfly use the endpoint routing tables
and the three explicit phase tables for active and idle pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram AxisWord

noncomputable section

theorem direct_kind {X J A : Type} [Fintype X] [Fintype J]
    [DecidableEq X] [DecidableEq J] [DecidableEq A] (e : X × J ↪ A) (s : Slot X) :
    (direct e s).kind = s.kind := by cases s <;> rfl

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchPhaseRead
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading phase coefficients from actual emitted slot descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram
  AxisWord SynchronizedBorrowing PhaseTable

noncomputable section

/-- Scalar-field dispatch used after looking up an axis and a batch. -/
noncomputable def phaseField {n : ℕ} (micro activeCount : ℕ) (bit : Fin 2) (pair : Fin n) (placed : ℂ) : ℂ :=
  if micro = 0 then placed else
    RoutedWalsh.table (fun s : Fin n => decide (s.val < activeCount)) (phaseRound micro) (bit,pair)

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotSchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading scalar actions from physical synchronized instruction rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff SynchronizedLayers.ScheduleProgram

variable {I X : Type} [Codec X] {s : Regime I} {bits : I → ℕ}

/-- The phase query produced at an address in a directed schedule. -/
noncomputable def directedQuery (plan : List (Bool × Row X)) (stage block : ℕ) : Bool × Option X :=
  let row := plan[stage]?.getD (false, (false,false), [])
  (row.1, readBlock row.2 block)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridBlockPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tensor phase pass in the physical order of synchronized blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code BoxFin SynchronizedBlocks PhaseStream ShortFourier

/-- Composing the local rank equivalences reads the synchronized block
tensor on its actual padded tape address. -/
noncomputable def blockCoefficient {k l : ℕ} {b : List (ℕ × ℕ)} (hb : BoxShape.Valid k l b)
    (hd : 4 ≤ b.length) (phase : ∀ j, BlockAddress (BoxAxis b) j → ℂ)
    (pos : Fin (2^k)) : ℂ :=
  letI := modulus_neZero hb
  ∏ j, phase j (regroup hd (BoxAxis b) ((recordIndex hb).symm pos) j)

/-- A guarded table stores one local phase for each possible padded address
of its block, including all unused cyclic slots. -/
noncomputable def blockLabelsMatch {α : Type*} {k l : ℕ} {b : List (ℕ × ℕ)} (hb : BoxShape.Valid k l b)
    (v : ∀ j, Fin (blockRadix b j) → α) (ideal : α → ℂ)
    (phase : ∀ j, BlockAddress (BoxAxis b) j → ℂ) : Prop :=
  letI := modulus_neZero hb
  ∀ j a, ideal (v j (blockAddressRank hb j a)) = phase j a

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPreparedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized phase layer from an ordinary setup header

The preparation program enumerates and rounds each small local block table.
The array pass reads the resulting raw nested records and applies their tensor
in physical order. A single additional polynomial in the descriptor scale
covers preparing the local entries, including all required copies.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Strip Staff PhaseStream PhaseTable BoxFin SynchronizedBlocks ShortFourier

/-- Local phase indexed by its padded block rank. The effective local
spectator/axis lookup only needs to realize this finite table. -/
noncomputable def phaseAtBlockRank {k l : ℕ} {b : List (ℕ × ℕ)} (hb : BoxShape.Valid k l b)
    (phase : ∀ j, BlockAddress (BoxAxis b) j → ℂ) (j : Fin (b.length/4)) (t : Fin (blockRadix b j)) : ℂ :=
  letI := modulus_neZero hb
  phase j ((blockAddressRank hb j).symm t)

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPlanDepth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth of the generated physical box word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff IntegerMultiplication.Strip
open SynchronizedLayers.ScheduleProgram SynchronizedBlocks

theorem orientRows_length {X : Type} (b : Bool) (xs : List X) :
    (orientRows (b,xs)).length = xs.length := by
  cases b <;> simp [orientRows, polyPush]

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Appending and discarding the padded spectator records

Padding operates on one flat list of marked complex grid records. The program
uses the first record to determine the word width of a canonical zero. It parks
the original-length ruler during the template and uses it to discard the added
records after the last selected-bit piece.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Padding

open IntegerMultiplication Code Space

variable {I : Type}

noncomputable def zeroLike (x : Dusk.Pair) : Dusk.Pair :=
  (x.1.map (fun _ => false), x.2.map (fun _ => false))

theorem easy_zeroLike : Easy zeroLike :=
  (Easy.fst.compose (Easy.const false).mapping).pair (Easy.snd.compose (Easy.const false).mapping)

theorem trip_zero {w : ℕ} (x : Dusk.day w) :
    (Dusk.trip x).map (fun _ => false) = Dusk.trip (0 : Dusk.day w) := by
  apply Bits.word_inject
  · simp
  · simp only [List.map_const', Dusk.trip_length, Dusk.trips, ZMod.val_zero]
    induction w + 1 with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Bits.value_cons,ih]

theorem zeroLike_mark {w : ℕ} (x : Dusk.Grain w) : zeroLike (Dusk.mark x) = Dusk.mark (0 : Dusk.Grain w) := by
  exact Prod.ext (trip_zero x.re) (trip_zero x.im)

noncomputable def prepare (p : (Tally × Tally) × List Dusk.Pair) :=
  ((p.1.1,zeroLike (p.2.headD ([], []))),(p.1.2,p.2))

theorem easy_prepare : Easy prepare :=
  ((Easy.fst.compose Easy.fst).pair ((Easy.snd.compose (Iter.leader ([],[]))).compose easy_zeroLike)).pair
    ((Easy.fst.compose Easy.snd).pair Easy.snd)

noncomputable def finish (p : List Dusk.Pair × Tally × List Dusk.Pair) :=
  (p.2.1,p.2.2 ++ p.1)

theorem easy_finish : Easy finish := by unfold finish; fun_prop

theorem size_replicate {Z : Type} [Codec Z] (n : ℕ) (z : Z) :
    size (List.replicate n z) = n * (size z + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]; omega

/-- The flat tape after appending `e` additional records on a known grid. -/
noncomputable def padded {w : ℕ} (e : ℕ) (x : List (Dusk.Grain w)) :=
  x.map Dusk.mark ++ List.replicate e (Dusk.mark (0 : Dusk.Grain w))

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshMint
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Expanding binary descriptor parameters to unary tape headers

Short binary arithmetic costs a polynomial in the descriptor scale. Each
large unary field is materialized for a separate linear charge in its size.
Pairs preserve this accounting, so a prefix and a suffix can both be large.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Strip Carry

variable {I A B : Type} [Codec A] [Codec B] {r : Regime I}

/-- Computing `f` from the descriptor using its serialized result size plus
polynomial setup. This definition also encompasses mixed binary/unary headers. -/
noncomputable def Mint (r : Regime I) (f : I → A) : Prop :=
  ∃ t, Dom r.scale t ∧ Task (fun i => t i + size (f i)) r.header (send ∘ f)

namespace Mint

/-- Read the short binary result and emit exactly that many unary units. -/
theorem tally {f : I → ℕ} (hf : Figure r f) : Mint r (Code.tally ∘ f) := by
  obtain ⟨words,built,correct⟩ := hf
  have ds : Dom r.scale (fun i => size (words i)) := Regime.Small.extent built
  obtain ⟨b,db,cmd⟩ := built
  have run := cmd.compose (rice.on words)
  simp only [correct] at run
  refine ⟨_,db.add ds, run.mono ?_⟩
  intro i
  change b i + (size (words i) + f i) ≤ b i + size (words i) + size (Code.tally (f i))
  rw [size_tally, tally_length]
  omega

/-- Emit two computed fields in order. Only linear rescans of the emitted
fields are needed to place the pair in its specified order. -/
theorem pair {f : I → A} {g : I → B} (hf : Mint r f) (hg : Mint r g) : Mint r (fun i => (f i,g i)) := by
  obtain ⟨a,da,ca⟩ := hf
  obtain ⟨b,db,cb⟩ := hg
  refine ⟨_,(r.gauge.add da).add db, ?_⟩
  have left := (Task.copy r.header).compose (ca.left r.header)
  have cmd := left.compose (cb.right (send ∘ f))
  apply cmd.bound 2
  intro i
  change (r.header i).count + (a i + size (f i)) + (size (f i) + (b i + size (g i))) + 1 ≤
    2 * ((r.header i).count + a i + b i + size (f i,g i) + 1)
  simp only [size_prod]; omega

/-- One degree and one coefficient suffice uniformly. Time and space include
reading the initial descriptor, constructing its fields, and the entire output. -/
theorem bounded {f : I → A} (h : Mint r f) : ∃ d C : ℕ,
    let cost i := C*(r.scale i+1)^d + size (f i)
    Space.BoundedTask cost cost r.header (send ∘ f) := by
  obtain ⟨t,dt,cmd⟩ := h
  obtain ⟨d,C,hC⟩ := r.gauge.add dt
  refine ⟨d,C,?_⟩
  apply (Space.BoundedTask.of_time cmd).mono <;> intro i <;> have := hC i <;> dsimp only at * <;> omega

end Mint
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform computation of the selected-Walsh padding descriptor

A binary power is needed for every candidate exponent tested by the floor
logarithm. The candidate range is controlled by the supplied unary bit count;
even the unsuccessful powers have only polynomially many bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PaddingHeader

open IntegerMultiplication Code Carry Staff Strip

theorem markedPrefix (n m : ℕ) (h : m ≤ n) :
    (List.ofFn (fun i : Fin n => tally (if i.val < m then 1 else 0))).flatten = tally m := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    simp [hm, tally]
  | succ n ih =>
    rw [List.ofFn_succ]
    cases m with
    | zero => simpa only [List.flatten_cons, Nat.not_lt_zero, ↓reduceIte, tally, List.replicate_zero, List.nil_append]
                using ih 0 (by omega)
    | succ m =>
      have ht := ih m (by omega)
      simp only [List.flatten_cons, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
        Fin.val_succ, Nat.succ_lt_succ_iff, ht, tally_succ]
      rfl

end PhysicalWalsh.PaddingHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling stream operations in the scope of a recursive Walsh call

The local scan constant can depend on the fixed instruction template. Each
execution of the recursive command is charged its supplied time exactly once.
The child arena has coefficient one even when several children are executed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {U X Y : Type*} {m : Meter U} {n n' : ℕ} {u : X → U} {q r v : X → Tree}

namespace ClosedRuns

variable {c : Cmd} {time space : X → ℕ}

theorem on (h : ClosedRuns c time space q r) (v : Y → X) :
    ClosedRuns c (time ∘ v) (space ∘ v) (q ∘ v) (r ∘ v) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun y => h (v y)⟩

end ClosedRuns

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_rev _root_.OAI.Computability.IntegerMultiplication.Packed.empty_val _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical address order of a normalized scale pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleStream
open IntegerMultiplication Code

theorem code_bits (xs : List Bool) :
    Adic.code (xs.map digit) = Bits.value xs := by
  induction xs with
  | nil => rfl
  | cons b l ih => cases b <;> simp [digit, Adic.code, ih]

theorem word_at (w : Adic.Raw 2) (v : Tally) (hw : w.length = v.length) :
    (Adic.shoots 2 v)[Adic.code w.reverse]? = some w := by
  induction v generalizing w with
  | nil =>
    have e : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    rfl
  | cons t v ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      have h : w.length = v.length := Nat.succ.inj hw
      have cap := Adic.limit w.reverse
      simp only [List.length_reverse, h] at cap
      rw [Adic.shoots_cons, Adic.stretch,
        show List.finRange 2 = [0,1] by decide, List.map_cons, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.reverse_cons, Adic.cat, List.length_reverse, h]
      change (_ ++ _)[Adic.code w.reverse + 2 ^ v.length * (b.val + 2 * 0)]? = _
      have len : ((Adic.shoots 2 v).map (List.cons (0 : Fin 2))).length = 2^v.length := by simp
      fin_cases b
      · simp only [Fin.isValue, Nat.mul_zero, Nat.add_zero]
        rw [List.getElem?_append_left (len ▸ cap), List.getElem?_map, ih w h]
        rfl
      · simp only [Fin.isValue, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        rw [List.getElem?_append_right (by rw [len]; omega), len, Nat.add_sub_cancel,
          List.getElem?_map, ih w h]
        rfl

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleSpectator
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeating selector tags across spectator addresses

A prefix spectator traverses the entire active table once per prefix. A suffix
spectator reuses each tag for a consecutive run of suffix addresses. The cost
includes construction and traversal of both streams of copies.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleSpectator

open IntegerMultiplication.Code

variable {X I : Type*}

/-- A suffix moves the address to the specified copy of the active tag. -/
theorem suffix_get {b j s : ℕ} {xs : List X} {x : X}
    (hj : xs[j]? = some x) (hs : s < b) :
    (suffix b xs)[j*b+s]? = some x := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    change (List.replicate b a ++ suffix b xs)[j*b+s]? = _
    cases j with
    | zero =>
      have e : a = x := Option.some.inj hj
      subst a
      simpa [hs] using
        (List.getElem?_append_left (l₂ := suffix b xs)
          (show s < (List.replicate b x).length by simpa using hs))
    | succ j =>
      rw [List.getElem?_append_right (by rw [List.length_replicate, Nat.succ_mul]; omega), List.length_replicate,
        show (j+1)*b+s-b = j*b+s by rw [Nat.succ_mul]; omega]
      exact ih hj

/-- In prefix-major, active-address, suffix-minor order, every spectator
coordinate selects precisely the tag of the active address. -/
theorem expand_get {p b i j s : ℕ} {xs : List X} {x : X}
    (hi : i < p) (hj : xs[j]? = some x) (hs : s < b) :
    (expand p b xs)[i*(xs.length*b)+j*b+s]? = some x := by
  have jc : j < xs.length := (List.getElem?_eq_some_iff.mp hj).choose
  have bound : j*b+s < xs.length*b :=
    (show j*b+s < (j+1)*b by rw [Nat.succ_mul]; omega).trans_le
      (Nat.mul_le_mul_right b jc)
  induction p generalizing i with
  | zero => omega
  | succ p ih =>
    rw [expand, List.replicate_succ, List.flatten_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by simpa using bound)]
      exact suffix_get hj hs
    | succ i =>
      rw [List.getElem?_append_right (by rw [length_suffix, Nat.succ_mul]; omega),
        length_suffix, show (i+1)*(xs.length*b)+j*b+s-xs.length*b =
          i*(xs.length*b)+j*b+s by rw [Nat.succ_mul]; omega]
      exact ih (by omega)

end KernelScaleSpectator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A direct two-bit normalized Walsh pass on consecutive records

Each four-record group is one two-bit fiber. The columns and rows are in
ascending binary order, with the low bit first. The four signed accumulators
are shifted once, and every output returns to its slot in the flat stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open IntegerMultiplication Code KernelPass

noncomputable def coeff (y x : Fin 4) : Coefficient :=
  (if bits y 0 * bits x 0 + bits y 1 * bits x 1 = 0 then 1 else -1, 1)

@[simp] theorem coefficient_value (y x : Fin 4) : value (coeff y x) = pairEntry (bits y) (bits x) := by
  unfold value coeff pairEntry
  split <;> norm_num

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rounded selected-piece transform on an ordered flat stream

A node has one contiguous active bit field, surrounded by arbitrary prefix
and suffix spectators. Only the quotient and remainder of the prefix by the
batch width are used when splitting and merging. Moving to a child merely
reclassifies the other slots as spectators of its active field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh

noncomputable def groups (W : ℕ) (s : Shape) := max 1 (s.pref / W)

noncomputable def inner (A : ℕ) (s : Shape) := 2^(grow A s.level) * s.suff

noncomputable def count (A : ℕ) (s : Shape) := s.pref * inner A s

/-- Child `axis` of an `A`-slot node, in high-to-low slot order. -/
noncomputable def descend (A W : ℕ) (axis : Fin A) (s : Shape) : Shape where
  level := s.level-1
  pref := groups W s * 2^(axis.val * grow A (s.level-1))
  suff := 2^((A-1-axis.val) * grow A (s.level-1)) * s.suff
  w := s.w
  pref_pos := Nat.mul_pos (Nat.zero_lt_one.trans_le (Nat.le_max_left ..)) (by positivity)
  suff_pos := Nat.mul_pos (by positivity) s.suff_pos

/-- A total array model. Tape storage reads the initial `count` entries. -/
noncomputable abbrev Data (s : Shape) := ℕ → Dusk.Grain s.w

noncomputable def lane (A W : ℕ) (s : Shape) (x : Data s) (b : Fin W) (n : ℕ) : Dusk.Grain s.w :=
  x ((n / inner A s * W + b.val) * inner A s + n % inner A s)

noncomputable def unlane {W : ℕ} (A : ℕ) (hW : 0 < W) (s : Shape) (x : Fin W → Data s) (n : ℕ) : Dusk.Grain s.w :=
  x ⟨n / inner A s % W, Nat.mod_lt _ hW⟩ (n / inner A s / W * inner A s + n % inner A s)

/-- Every admissible nonterminal gets a whole positive number of work batches. -/
theorem groups_eq_div {W : ℕ} {s : Shape} (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) :
    groups W s = s.pref/W := by
  have hdiv : W ∣ s.pref := (dvd_pow_self _ hl.ne').trans hd
  have pos : 0 < s.pref / W := Nat.div_pos (Nat.le_of_dvd s.pref_pos hdiv)
    (Nat.pos_of_dvd_of_pos hdiv s.pref_pos)
  exact max_eq_right pos

theorem groups_mul {W : ℕ} {s : Shape} (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) :
    groups W s * W = s.pref := by
  rw [groups_eq_div hl hd]
  exact Nat.div_mul_cancel ((dvd_pow_self _ hl.ne').trans hd)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A concrete recursive invocation on a flat stream of grid records

The semantic index carries divisibility and accumulator range proofs. The
machine sees only the compact descriptor and the list of marked complex grid
records. Its output is the recursively evaluated transform in the same order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

/-- Ascending physical address order, with both components of each signed record. -/
noncomputable def flat (A : ℕ) (s : Shape) (x : Data s) := (List.range (count A s)).map (Dusk.mark ∘ x)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered headers for the even Walsh pieces

At digit position `j`, the lower digits occupy twice the remainder modulo
`A^j` selected bits. Each of the next pieces consumes another `2*A^j` bits.
Both spectator counts in the resulting header refer to the same padded array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open PhysicalWalshNode

theorem offset_add_grow_le {A s j t : ℕ} (ht : t < digit A s j) :
    offset A s j t + grow A j ≤ s := by
  have h := Nat.mul_le_mul_left (A^j) (ht.trans_le (Nat.mod_le (s/2 / A^j) A))
  change A^j*(t+1) ≤ A^j*(s/2 / A^j) at h
  have h' := Nat.mod_add_div (s/2) (A^j)
  calc
    offset A s j t + grow A j = 2 * ((s/2) % A^j + A^j*(t+1)) := by unfold offset grow; ring
    _ ≤ 2*(s/2) := Nat.mul_le_mul_left 2 (by omega)
    _ ≤ s := by omega

/-- The active piece lies between the leading spectator and trailing bit fields. -/
noncomputable def shape (A W : ℕ) (hW : 0 < W) (k s w j t : ℕ) : Shape where
  level := j
  pref := WalshPadding.paddedRows (2^(k-s)) W (WalshPadding.depth A s) * 2^offset A s j t
  suff := 2^(s-offset A s j t-grow A j)
  w := w
  pref_pos := Nat.mul_pos ((Nat.two_pow_pos _).trans_le (WalshPadding.rows_le_paddedRows hW)) (by positivity)
  suff_pos := Nat.two_pow_pos _

/-- Positions run in increasing order, with repetitions consecutive. -/
noncomputable def schedule (A W : ℕ) (hW : 0 < W) (k s w : ℕ) : List Shape :=
  (List.ofFn fun j : Fin (walshPieceDigits A s).length =>
    List.ofFn fun t : Fin (digit A s j) => shape A W hW k s w j t).flatten

theorem count_shape {A W : ℕ} (hW : 0 < W) (k s w j t : ℕ) (ht : t < digit A s j) :
    count A (shape A W hW k s w j t) =
      WalshPadding.paddedRows (2^(k-s)) W (WalshPadding.depth A s) * 2^s := by
  have h := offset_add_grow_le ht
  change (_ * 2^offset A s j t) * (2^grow A j * 2^(s-offset A s j t-grow A j)) = _
  rw [Nat.mul_assoc, ← pow_add, ← pow_add, show offset A s j t +
    (grow A j + (s-offset A s j t-grow A j)) = s by omega]

theorem pref_dvd {A W : ℕ} (hA : 1 < A) (hW : 0 < W) (k s w : ℕ)
    (j : Fin (walshPieceDigits A s).length) (t : ℕ) :
    W^j.val ∣ (shape A W hW k s w j t).pref := by
  have hj := (Nat.lt_digits_length_iff hA _).mp j.isLt
  have hd : j.val ≤ WalshPadding.depth A s := Nat.le_log_of_pow_le hA hj
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow W hd) _) _

theorem mem_schedule {A W : ℕ} (hW : 0 < W) (k s w : ℕ) (z : Shape) :
    z ∈ schedule A W hW k s w ↔ ∃ (j : Fin (walshPieceDigits A s).length) (t : Fin (digit A s j)),
      shape A W hW k s w j t = z := by
  simp [schedule, List.mem_flatten, List.mem_ofFn]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceHeaders
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical descriptor list for the selected even Walsh pieces

The outer loop enumerates the base-`A` digit positions; the inner loop
emits one descriptor for each copy of that piece. The offset is measured in
the selected field. Leading spectator rows therefore contain the offset
factor, while the trailing spectator length contains the remaining bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Carry Staff Strip PhysicalWalshNode

variable {I : Type} {r : Regime I} {k s w j t : I → ℕ}

/-- The conventional compact controller header carries the word width as the
positive unary length `w+1`. -/
noncomputable def scheduleInput : Regime (ℕ × ℕ × ℕ) where
  scale p := p.1 + p.2.1 + p.2.2
  header p := send ((tally p.1,tally p.2.1),tally (p.2.2+1))
  gauge := by
    refine ⟨1,7,fun p => ?_⟩
    change size ((tally p.1,tally p.2.1),tally (p.2.2+1)) ≤ 7*((p.1+p.2.1+p.2.2)+1)^1
    simp only [size_prod, size_tally, tally_length, pow_one]
    omega

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running consecutive variable-cost pieces on one ordered stream

The command tests the physical agenda for the empty-list constructor. At a
cons it calls the same header-driven piece program, retains the remaining
headers, and tail-calls its own dispatcher. The integral clock sums the
individual piece costs. One arena holds the stream and the outstanding agenda.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Sequence

open IntegerMultiplication Code Space

variable {I H D : Type} [Codec H] [Codec D]

noncomputable def body (c : Cmd) : Cmd := splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun _ => .pass)
    ((pack 0).join ((pack 0).join (c.join (.again 0)))))

open CommonRegisters GeneratorSyntax

end PhysicalWalsh.Sequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the generated base-digit agenda

The complete list of recursive piece headers is constructed from the compact
width counters on tape. The integer clock counts the occurrences of every
recursion depth with exactly its base-`A` digit multiplicity.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode

/-- Total field for indexing a finite physical schedule. -/
noncomputable def levelAt (l : List Shape) (j : ℕ) := (l[j]?).elim 0 Shape.level

@[simp] theorem levelAt_fin (l : List Shape) (j : Fin l.length) : levelAt l j = (l.get j).level := by
  simp [levelAt]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded even-piece execution on the padded record stream

The semantic trajectory calls the recursive rounded program at every active
piece of the generated schedule. A representation guard is required at these
actual calls. The geometry supplies every fanout divisibility witness and
keeps the padded record count fixed across the whole sequence.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

theorem get_geometry {A : ℕ} (ha : 1 < A) (k s w : ℕ) (j : Fin (schedule A W hw k s w).length) :
    let u := (schedule A W hw k s w).get j
    u.w=w ∧ count A u=extent A W k s ∧ W^u.level ∣ u.pref := by
  intro u
  obtain ⟨d,t,he⟩ := (mem_schedule hw k s w u).mp (List.get_mem _ j)
  rw [← he]
  exact ⟨rfl,count_shape hw _ _ _ _ _ t.isLt,pref_dvd ha hw _ _ _ d _⟩

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact execution of finite stream row banks

An input to a plan is an indexed bank of streams. Routing, forking and
combining banks preserve independent address coordinates. Only child
transforms contribute to the call count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset

noncomputable abbrev Bank (A h i : ℕ) := Fin i → Addr A h → ℚ

namespace Plan

/-- Matrix action of a plan on a row bank. -/
noncomputable def applyAt {A i o : ℕ} (p : Plan A i o) (h : ℕ) (x : Bank A h i) : Bank A h o :=
  Function.curry ((p.eval h).mulVec (Function.uncurry x))

theorem eval_eq_of_applyAt {A i o h : ℕ} {p : Plan A i o} {M : RowMatrix A h i o}
    (hp : ∀ x, p.applyAt h x = Function.curry (M.mulVec (Function.uncurry x))) :
    p.eval h = M := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  simpa only [applyAt, Function.uncurry_curry] using congrArg Function.uncurry (hp (Function.curry v))

theorem applyAt_seq {A i j o h} (p : Plan A j o) (q : Plan A i j) (x : Bank A h i) :
    (p.seq q).applyAt h x = p.applyAt h (q.applyAt h x) := by
  simp [applyAt, eval, Matrix.mulVec_mulVec]

theorem applyAt_mix {A i o h : ℕ} (c : Fin o → Fin i → Coefficient) (x : Bank A h i) :
    (Plan.mix c).applyAt h x = fun b y => ∑ a, value (c b a) * x a y := by
  funext b y
  simp [applyAt, eval, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

theorem applyAt_parallel {A i j o u h : ℕ} (p : Plan A i o) (q : Plan A j u)
    (x : Bank A h i) (y : Bank A h j) :
    (p.parallel q).applyAt h (Fin.append x y) = Fin.append (p.applyAt h x) (q.applyAt h y) := by
  funext b z
  refine Fin.addCases (fun l => ?_) (fun r => ?_) b <;>
    simp only [applyAt, eval, directSum, Function.curry_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Function.uncurry, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right] <;>
    rw [Fin.sum_univ_add] <;> simp

theorem applyAt_route {A i o h : ℕ} (r : Fin o → Fin i) (x : Bank A h i) :
    (route r).applyAt h x = x ∘ r := by
  rw [route, applyAt_mix]
  funext i a
  rw [Finset.sum_eq_single (r i)]
  · simp [value]
  · intro j _ hj
    simp [hj, value]
  · simp

theorem applyAt_fork {A i o u h : ℕ} (p : Plan A i o) (q : Plan A i u) (x : Bank A h i) :
    (p.fork q).applyAt h x = Fin.append (p.applyAt h x) (q.applyAt h x) := by
  rw [fork, applyAt_seq, applyAt_route]
  have hx : x ∘ Fin.append (id : Fin i → Fin i) id = Fin.append x x := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp only [Function.comp_apply, Fin.append_left, Fin.append_right, id_eq]
  rw [hx, applyAt_parallel]

theorem applyAt_iterate {A i h : ℕ} (p : Plan A i i) (n : ℕ) (x : Bank A h i) :
    (p.iterate n).applyAt h x = (p.applyAt h)^[n] x := by
  induction n with
  | zero => simp [iterate, applyAt_route]
  | succ n ih => rw [iterate, applyAt_seq, ih, Function.iterate_succ_apply']

end Plan
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassHermite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the full-rate binary Hermite correction

The first bank of predictor outputs is retained while its check syndromes
are formed. The cubic predictor term therefore needs only two more
applications. One last predictor application acts on the correction bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset OAI.LinearAlgebra.FiniteFourier

namespace Plan

variable {A W s h : ℕ}

theorem applyAt_parallel_parts {i j o u : ℕ} (p : Plan A i o) (q : Plan A j u)
    (x : Bank A h (i+j)) :
    (p.parallel q).applyAt h x =
      Fin.append (p.applyAt h (leftPart x)) (q.applyAt h (rightPart x)) := by
  rw [← applyAt_parallel, append_parts]

/-- Combine paired rows at each address with fixed dyadic weights. -/
noncomputable def combine {A W : ℕ} (u v : Coefficient) : Plan A (W+W) W :=
  .mix fun i => Fin.append (fun j => if j = i then u else (0,0))
    (fun j => if j = i then v else (0,0))

theorem applyAt_combine (u v : Coefficient) (x y : Bank A h W) :
    (combine u v).applyAt h (Fin.append x y) =
      fun i z => value u * x i z + value v * y i z := by
  rw [combine, applyAt_mix]
  funext i z
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have step (k : Coefficient) (b : Bank A h W) :
      ∑ j, value (if j = i then k else (0,0)) * b j z = value k * b i z := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj, value]
    · simp
  rw [step, step]

/-- Build the two-bank correction, allowing already flattened coefficient
matrices for both the checks and the return from checks. The compressed
table takes predicted checks first and original checks second. -/
noncomputable def hermite (p : Plan A W W) (gather : Plan A W s) (scatter : Plan A s W)
    (table : Plan A (s+s) (s+s)) : Plan A W W :=
  let keep : Plan A W W := route id
  let project : Plan A (W+W) W := route (Fin.castAdd W)
  let cubic := ((combine (3,1) (-1,1)).seq (keep.fork (p.iterate 2))).seq project
  let syndromes := table.seq (gather.parallel gather)
  let corrected := (scatter.parallel scatter).seq syndromes
  let residual := ((combine (-1,0) (1,0)).seq (p.parallel keep)).seq corrected
  ((combine (1,0) (1,0)).seq (cubic.fork residual)).seq (p.fork keep)

theorem calls_hermite (p : Plan A W W) (gather : Plan A W s) (scatter : Plan A s W)
    (t : Plan A (s+s) (s+s)) :
    (hermite p gather scatter t).calls =
      4 * p.calls + 2 * gather.calls + 2 * scatter.calls + t.calls := by
  simp only [hermite, combine, calls_fork, calls, calls_route, calls_iterate]
  omega

/-- Exact operator of the composed plan, including the forward and inverse
table used on the two compressed check banks. -/
theorem applyAt_hermite (p : Plan A W W) (gather : Plan A W s) (scatter : Plan A s W)
    (t : Plan A (s+s) (s+s)) (x : Bank A h W) :
    (hermite p gather scatter t).applyAt h x =
      let px := p.applyAt h x
      let out := t.applyAt h (Fin.append (gather.applyAt h px) (gather.applyAt h x))
      let z := scatter.applyAt h (leftPart out)
      let fz := scatter.applyAt h (rightPart out)
      fun i ω => px i ω - (1/2 : ℚ) * (((p.applyAt h)^[2] px) i ω - px i ω) -
        (p.applyAt h z) i ω + fz i ω := by
  dsimp only
  simp only [hermite, applyAt_seq, applyAt_fork, applyAt_route, Function.comp_id,
    applyAt_iterate, applyAt_parallel_parts,
    leftPart_append, rightPart_append, applyAt_combine]
  have proj : Fin.append (p.applyAt h x) x ∘ Fin.castAdd W = p.applyAt h x :=
    leftPart_append ..
  rw [proj]
  funext i ω
  norm_num [value]
  ring

end Plan
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassAxes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact normalized transforms and slot reindexings in stream plans

The direct spectral conversions used in Hermite repair cost exactly one call
per axis and per independent row. The complex interpretation of each rational
kernel is the corresponding tensor of normalized Walsh matrices. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Finset Matrix SynchronizedPadding
open scoped BigOperators

variable {A : ℕ}

noncomputable def pairM : Matrix bitPair bitPair ℚ := pairEntry

noncomputable def stage (a b : Fin A) : Matrix bitPair bitPair ℚ :=
  if b = a then pairM else 1

theorem tensor_stage (a : Fin A) : tensorMatrix (stage a) = childEntry a := by
  ext y x
  classical
  change (∏ b, stage a b (y b) (x b)) = childEntry a y x
  unfold childEntry
  split_ifs with hs
  · rw [prod_eq_single a]
    · simp [stage, pairM]
    · intro b _ hb
      simp [stage, hb, Matrix.one_apply, hs b hb]
    · simp
  · push Not at hs
    obtain ⟨b,hb,hne⟩ := hs
    exact prod_eq_zero (mem_univ b) (by simp [stage, hb, Ne.symm hne])

theorem single_conversion {h : ℕ} (a : Fin A) :
    oneRow (Plan.eval h (.child a)) =
      tensorMatrix (fun _ : Fin h => tensorMatrix (stage a)) := by
  rw [tensor_stage]
  rfl

theorem oneRow_identity (h : ℕ) :
    oneRow (identity (A := A) |>.eval h) = 1 := by
  ext y x
  change (if x = y then value (1,0) else 0) = _
  simp [value, Matrix.one_apply, eq_comm]

theorem fullConversion_matrix (h : ℕ) (axes : List (Fin A)) :
    oneRow ((fullConversion axes).eval h) =
      tensorMatrix (fun _ : Fin h => tensorMatrix
        (fun b : Fin A => (axes.map (fun a => stage a b)).prod)) := by
  induction axes with
  | nil => simp [fullConversion, oneRow_identity]
  | cons a axes ih =>
    change oneRow (Plan.eval h (.child a) * (fullConversion axes).eval h) = _
    rw [oneRow_mul, single_conversion, ih, ← tensorMatrix_mul]
    simp only [← tensorMatrix_mul, List.map_cons, List.prod_cons]

theorem stage_word (a : Fin A) (axes : List (Fin A)) (h : axes.Nodup) :
    (axes.map (fun b => stage b a)).prod = if a ∈ axes then pairM else 1 := by
  induction axes with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.prod_cons, ih hl, List.mem_cons]
    by_cases e : a = b
    · subst b
      simp [stage, hb]
    · simp [stage, e]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMatrixTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite row matrices selected by the frequency signature

All entries of a fixed rectangular table can be applied at each streamed
address. The selector uses only the xor-sum of fixed per-column queries.
Conversions to and from the frequency domain charge each basis row once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset

variable {A h i o m n : ℕ}

theorem applyAt_collect (p : Fin n → Plan A i 1) (x : Bank A h i) (b : Fin n) :
    (collect n p).applyAt h x b = (p b).applyAt h x 0 := by
  induction n with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    rw [collect, applyAt_fork]
    refine Fin.lastCases ?_ (fun j => ?_) b
    · change Fin.append _ _ (Fin.natAdd n (0 : Fin 1)) = _
      rw [Fin.append_right]
    · change Fin.append _ _ (Fin.castAdd 1 j) = _
      rw [Fin.append_left, ih]

theorem applyAt_perRow (p : Fin n → Plan A 1 1) (x : Bank A h n) (b : Fin n) :
    (perRow p).applyAt h x b = (p b).applyAt h (fun _ => x b) 0 := by
  rw [perRow, applyAt_collect, applyAt_seq, applyAt_route]
  rfl

theorem applyAt_scale (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Coefficient) (x : Bank A h 1) (b : Fin 1) (y : Addr A h) :
    (scale m test c).applyAt h x b y = value (c (∑ t, test (y t))) * x 0 y := by
  simp [applyAt, eval, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

theorem applyAt_matrixTable (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Fin o → Fin i → Coefficient)
    (x : Bank A h i) (b : Fin o) (y : Addr A h) :
    (matrixTable test c).applyAt h x b y =
      ∑ a, value (c (∑ t, test (y t)) b a) * x a y := by
  simp [matrixTable, applyAt_collect, applyAt_seq, applyAt_mix, applyAt_scale, applyAt_route, value]

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFrequency
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frequency coordinates for streamed repair stages

The exact two-bit rational Walsh kernel is an involution. Tensoring first
over physical axes and then over columns gives a single involution on rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset SynchronizedPadding

variable {A h n i o m : ℕ}

noncomputable def frequency (x : Bank A h n) : Bank A h n := fun b => walshMatrix A h *ᵥ x b

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshKernelAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bit positions in the physical Walsh kernel's active ordinal

The selector serializes lane, column, and pair bit in that order, from most
significant to least significant. Reversing this ordinal gives its position
for natural-number bit tests.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open IntegerMultiplication KernelSelectorAlign KernelScaleStream KernelScaleLayout

theorem value_testBit (s : List Bool) (i : ℕ) (hi : i < s.length) :
    (Bits.value s).testBit i = s[i] := by
  induction s generalizing i with
  | nil => simp at hi
  | cons b s ih =>
    have hv : Bits.value (b::s) = Nat.bit b (Bits.value s) := by
      cases b <;> simp [Bits.value_cons, Nat.bit_val, Nat.add_comm]
    rw [hv]
    cases i with
    | zero => simp
    | succ i => simpa only [Nat.testBit_bit_succ, List.getElem_cons_succ] using ih i (by simpa using hi)

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exact kernel plan on a packed even-width Walsh piece

A correct recursive kernel plan acts on the paired columns of an active
address. Their slot-major tape serialization gives the same normalized
character on the packed ordinal. Each row of the template keeps its own
input bank throughout the resulting Walsh transform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open Finset Matrix KernelPass SynchronizedPair

noncomputable section

noncomputable def bitFactor (x y : Bool) : ℂ := (w : ℂ) * (if x && y then -1 else 1)

theorem bitPair (y x : Fin 2 → ZMod 2) :
    (pairEntry y x : ℂ) = ∏ b, bitFactor (decide (y b = 1)) (decide (x b = 1)) := by
  have h (a b c d : ZMod 2) :
      (((if a*c + b*d = 0 then 1/2 else -(1/2)) : ℚ) : ℂ) =
        bitFactor (decide (a = 1)) (decide (c = 1)) *
          bitFactor (decide (b = 1)) (decide (d = 1)) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp +decide [bitFactor] <;> norm_num <;>
      first | linear_combination KernelNormalization.normalization_pair | linear_combination -KernelNormalization.normalization_pair
  rw [Fin.prod_univ_two]
  exact h (y 0) (y 1) (x 0) (x 1)

end
end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal action and Euclidean gain of a complete physical Walsh node

A node preserves both spectator fields. Its active field has even bit width
at every recursion level, including level zero. In packed physical order
the normalized matrix on that field is the rational paired-column kernel.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Kronecker PhysicalWalshNode KernelPass SynchronizedPadding

noncomputable section

noncomputable abbrev Address (A : ℕ) (s : Shape) := Fin (2^grow A s.level)

noncomputable def ordinal (A : ℕ) (s : Shape) :
    (Fin s.pref × Fin s.suff) × Address A s ≃ Fin (count A s) :=
  ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))).trans
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestLocal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded P192 local scans

A local P192 scan starts with a tree whose volume and running time are both
bounded by its allowance. These two bounds control the size of every live
register and the call depth during the scan.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication.Code IntegerMultiplication.Strip NearSquareRoot.Space

variable {I : Type*} {w : I → ℝ} {p q : I → Tree}

/-- A uniform linear local time bound gives a uniform linear working space
bound when the input tree also fits the allowance. -/
theorem carries_bounded (h : Carries w p q) :
    BoundedTask (fun i => ⌈w i⌉₊) (fun i => ⌈w i⌉₊) p q := by
  obtain ⟨_, t, prog, T, ht⟩ := h.runs
  obtain ⟨S, hs⟩ := h.small
  have time (i : I) : t i + 1 ≤ T * ⌈w i⌉₊ := by
    exact_mod_cast (ht i).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg T))
  have size (i : I) : (p i).count ≤ S * ⌈w i⌉₊ := by
    exact_mod_cast (hs i).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg S))
  apply (BoundedTask.of_time prog).bound T (S+T)
  · intro i
    exact (time i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · intro i
    calc
      _ = (p i).count + (t i + 1) := Nat.add_assoc ..
      _ ≤ S * ⌈w i⌉₊ + T * ⌈w i⌉₊ := Nat.add_le_add (size i) (time i)
      _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTriangular
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descending-row implementation of a triangular address change

A row first scales its diagonal field and then adds rational multiples of
earlier fields. Executing the rows in descending address order preserves the
source values needed by every row. The resulting list consists entirely of
legal P192 scaling and controlled-shift instructions, uniformly in the digit
width, and has zero recursive interchange calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeTriangular

open IntegerMultiplication IntegerMultiplication.Port

noncomputable section

variable {J : Type} [DecidableEq J] {d p : ℕ}
variable (slot : Fin d → Spot J) (diag : Fin d → Span p)
    (sub : Fin d → Fin d → Pinpoint p)

/-- A coordinate of the required lower triangular matrix applied to the
original vector of field addresses in the prime-power residue ring. -/
noncomputable def rowValue (f : ℕ) (x : Duplex J (Tower p f)) (i : Fin d) : Tower p f :=
  (diag i).land f * hear x (slot i) +
    ∑ k ∈ Finset.Iio i, (sub i k).stamp f * hear x (slot k)

end
end InterchangeTriangular

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSwapRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full-rate repair for the interchange queries

The coefficient extension, row mixers and spectral table depend only on the fixed
number of swaps and the finite ground ring. The tables are indexed by a binary
sign pattern, so they apply to every ordered field alphabet and every row size.
The power basis packs independent ground-ring rows into each extension row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace SwapRepair

open OAI.LinearAlgebra.FiniteFourier SwapSpectrum Matrix

variable (R : Type*) [CommRing R]

noncomputable abbrev Coeff (m : ℕ) := PrimeRepairExtension (-1 : R) 2 m
noncomputable abbrev Environment (m : ℕ) := PrimeRepairEnvironment (-1 : R) 2 m

noncomputable def components [Nontrivial R] (m : ℕ) : Coeff R m ≃ₗ[R] (BasisIndex m → R) :=
  (primeCyclotomicBasis (p := 2) (-1 : R) (primeRepairExtensionExponent 2 m)).equivFun

/-- The conditions for the clock matrices and Vandermonde checks hold in every
 nontrivial ring with two invertible, including finite rings of odd characteristic. -/
theorem exists_environment [Nontrivial R] (h : IsUnit (2 : R)) (m : ℕ) : Nonempty (Environment R m) :=
  exists_primeRepairEnvironment_of_sum (ℓ := 2) h (by norm_num) (by simp) m

noncomputable abbrev Table (m : ℕ) :=
  Pattern m → ((Fin (checks m) → Coeff R m) × (Fin (checks m) → Coeff R m)) →ₗ[Coeff R m]
    ((Fin (checks m) → Coeff R m) × (Fin (checks m) → Coeff R m))

variable {R} {m : ℕ}

theorem inverse_two (e : Environment R m) : (2 : Coeff R m) * e.invRadix = 1 := by
  simpa only [mul_comm, Nat.cast_ofNat] using e.invRadix_mul

theorem digit_sign {C : Type*} [LinearOrder C] (e : Environment R m)
    (a : Address (Fin m) C) (j : Fin m) : digitPhase e.root (pattern a j) = sign j a := by
  by_cases h : (a j).2 < (a j).1 <;> simp [pattern, h, sign, digitPhase_apply, ZMod.val_one_eq_one_mod]

theorem spectrum_swapAll {C : Type*} [LinearOrder C] (e : Environment R m)
    (f : Row (Fin m) C (Coeff R m)) (a : Address (Fin m) C) :
    let S := spectrum (List.finRange m) e.invRadix (inverse_two e) (C := C)
    S (fun x => f (swapAll x)) a = countQueryProduct e.root (pattern a) * S f a := by
  let S := spectrum (List.finRange m) e.invRadix (inverse_two e) (C := C)
  have hfold : ∀ js : List (Fin m), S (js.foldr swapRow f) a =
      (js.map (fun j => digitPhase e.root (pattern a j))).prod * S f a := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.foldr_cons]
      have h := congrFun (spectrum_diagonal (List.finRange m) e.invRadix (inverse_two e)
        (List.nodup_finRange m) (List.mem_finRange j) (js.foldr swapRow f)) a
      change S (swapRow j _) a = _ at h
      rw [h, ih, ← digit_sign e a j]
      simp [mul_assoc]
  have hall : (List.finRange m).foldr swapRow f = fun x => f (swapAll x) := by
    funext x
    change _ = f (fun i => (x i).swap)
    simpa only [List.mem_finRange, ite_true, if_true] using swapFold (List.finRange m) (List.nodup_finRange m) f x
  simpa only [hall, ← List.ofFn_eq_map, List.prod_ofFn, countQueryProduct] using hfold (List.finRange m)

/-- One pencil mixes the original row and one copy for each of the `m` elementary swaps. -/
noncomputable def stage {C : Type*} (e : Environment R m) :
    (Fin (width m) → Row (Fin m) C (Coeff R m)) → Fin (width m) → Row (Fin m) C (Coeff R m) :=
  let Q (j : Fin m) := LinearMap.funLeft (Coeff R m) (Coeff R m) (swap (C := C) j)
  queryPencilStage Q e.pencil.A₀ e.pencil.A

/-- The same table is evaluated at every row size, taking only the tuple of query signs. -/
noncomputable def run {C : Type*} [LinearOrder C] (e : Environment R m) (T : Table R m)
    (x : Fin (width m) → Row (Fin m) C (Coeff R m)) : Fin (width m) → Row (Fin m) C (Coeff R m) :=
  let S := spectrum (List.finRange m) e.invRadix (inverse_two e) (C := C)
  hermiteRepairProgram 2 e.invRadix ((stage e)^[order m])
    S (repairCheck e.nodes (checks m)) (T ∘ pattern) x

/-- One finite table works for all field lengths. The repaired answer on each
 independent row is the literal simultaneous permutation of all paired fields. -/
theorem exists_table (hm : 2 ≤ m) (e : Environment R m) :
    ∃ T : Table R m, ∀ (C : Type*) [LinearOrder C]
      (x : Fin (width m) → Row (Fin m) C (Coeff R m)) i a,
      run e T x i a = x i (swapAll a) := by
  let := e.orthogonal
  let z := countQueryProduct e.root (m := m)
  let p := countPredictorEigenvalue (m := m) (B := (order m) ^ clock m) e.root
  obtain ⟨T, hT⟩ := exists_fullRateHermiteRepair e.nodes e.separated e.invRadix_mul z
    (countQueryProduct_pow e.root) p (fun k => exceptionalShiftRowIndices k ((order m) ^ clock m))
    (fun k => exceptionalShiftRowIndices_card_le (by decide) hm k _) (by
      intro k i hi
      have hw := not_not.mp ((mem_exceptionalShiftRowIndices _ _).not.mp hi)
      exact eval_countPredictor_of_orthogonal e.root (isUnit_iff_exists_inv'.mpr ⟨_, e.invRadix_mul⟩)
        _ _ hw.1 (by simpa only [repairWindowLower_add_degree] using hw.2))
  refine ⟨T, ?_⟩
  intro C _ x i
  let S := spectrum (List.finRange m) e.invRadix (inverse_two e) (C := C)
  let k := pattern (C := C) (m := m)
  let Q (j : Fin m) := LinearMap.funLeft (Coeff R m) (Coeff R m) (swap (C := C) j)
  let P := (queryPencilStage Q e.pencil.A₀ e.pencil.A)^[order m]
  have hQ (j : Fin m) (f : Row (Fin m) C (Coeff R m)) (ω : Address (Fin m) C) :
      S (Q j f) ω = digitPhase e.root (k ω j) * S f ω := by
    rw [digit_sign e]
    exact congrFun (spectrum_diagonal (List.finRange m) e.invRadix (inverse_two e)
      (List.nodup_finRange m) (List.mem_finRange j) f) ω
  have hP (y : Fin (width m) → Row (Fin m) C (Coeff R m)) (r : Fin (width m)) (ω : Address (Fin m) C) :
      S (P y r) ω = p (k ω) r * S (y r) ω := by
    dsimp only [P]
    rw [queryPencilStage_eq_countPencilStep Q e.pencil.A₀ e.pencil.A e.root S k hQ e.pencil.L e.pencil.stage]
    exact countPencilStep_iterate_predictor e.root S k e.pencil.L e.pencil.power y r ω
  apply congrFun
  apply S.injective
  ext ω
  exact (hermite_from_pattern e.invRadix S k (repairCheck e.nodes (checks m)) p z T hT P hP x i ω).trans
    (spectrum_swapAll e (x i) ω).symm

/-- Matrix over the ground alphabet implementing an extension coefficient. -/
noncomputable def coefficientMatrix [Nontrivial R] (c : Coeff R m) : Matrix (BasisIndex m) (BasisIndex m) R :=
  Algebra.leftMulMatrix (primeCyclotomicBasis (p := 2) (-1 : R) (primeRepairExtensionExponent 2 m)) c

end SwapRepair

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePackedRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive requests over the same packed alphabet at every level -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom

variable {I F : Type} {b : ℕ}

/-- A record contains exactly the declared number of symbols, in tape order. -/
noncomputable def record (digit : F → Tree) (w : ℕ) (t : Tree) : Prop :=
  ∃ v : Fin w → F, t = stripe (Series.natural w) (digit ∘ v)

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBeadThreshold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A computable padding width for rectangular interchange

The upper bound uses just the number of spectator and field digits. The
unary descriptor containing this bound can be computed from the outer
regime's header even when the packed records themselves have unknown width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangePayload

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Staff

theorem told_length {I : Type} {r : Regime I} {P : I → Tape} (h : Told r P) :
    Realizes r (fun i => (P i).length) := by
  have t := h.shape.ez (Easy.ruler (X:=Tally) Easy.identity)
  simpa only [Realizes, box, Function.comp_def, ruler, shape, List.map_const', tally,
    List.length_map, id_eq] using t

theorem room_bounded (b : ℕ) (P : Tape) (hp : ∀ a ∈ P, a ≤ b) :
    room P ≤ b ^ P.length := by
  induction P with
  | nil => simp [room]
  | cons a P ih =>
    rw [room_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (hp a List.mem_cons_self) (ih fun j hj => hp j (List.mem_cons_of_mem _ hj))

end InterchangePayload

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpecialization
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single radix for the rational address instructions

The instruction set is finite once the shape of a stage is fixed. The prime
chosen here works for all positive field widths at once. Products,
inverse identities and zero entries of the address matrices are preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port Finset Matrix

variable {I J K : Type*} {R : Type} [CommRing R]

/-- Entrywise interpretation with invertible denominators in the addressed ring. -/
noncomputable def MatrixToken (A : Matrix I J ℚ) (B : Matrix I J R) : Prop :=
  ∀ i j, Token (A i j) (B i j)

theorem token_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → R)
    (h : ∀ i ∈ s, Token (f i) (g i)) : Token (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Token.zero : Token 0 (0 : R))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

namespace MatrixToken

theorem unique {A : Matrix I J ℚ} {B C : Matrix I J R}
    (h : MatrixToken A B) (g : MatrixToken A C) : B = C := by
  ext i j
  exact (h i j).unique (g i j)

theorem one [DecidableEq I] : MatrixToken (1 : Matrix I I ℚ) (1 : Matrix I I R) := by
  intro i j
  by_cases h : i = j
  · simpa [Matrix.one_apply, h] using (Token.unit : Token 1 (1 : R))
  · simpa [Matrix.one_apply, h] using (Token.zero : Token 0 (0 : R))

theorem mul [Fintype J] {A : Matrix I J ℚ} {B : Matrix J K ℚ}
    {A' : Matrix I J R} {B' : Matrix J K R} (hA : MatrixToken A A') (hB : MatrixToken B B') :
    MatrixToken (A * B) (A' * B') := by
  intro i k
  apply token_sum
  exact fun j _ => (hA i j).mul (hB j k)

theorem prod [Fintype I] [DecidableEq I] {T : Type*} (s : List T)
    (A : T → Matrix I I ℚ) (A' : T → Matrix I I R) (h : ∀ a ∈ s, MatrixToken (A a) (A' a)) :
    MatrixToken ((s.map A).prod) ((s.map A').prod) := by
  induction s with
  | nil => exact one
  | cons a s ih =>
    exact mul (h a (.head ..)) (ih (fun b hb => h b (.tail _ hb)))

end MatrixToken

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarGather
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Performing an aligned transvection batch using controlled shifts

Matrices act on columns. Thus the transvections of a matrix product are
executed from right to left. Spectator fields are allowed to be occupied.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port Matrix

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] {p : ℕ}

/-- The prime-power specialization of an elementary address change. -/
noncomputable def encodedTransvection (code : ℚ → Pinpoint p) (f : ℕ)
    (a : TransvectionStruct I ℚ) : Matrix I I (Tower p f) :=
  Matrix.transvection a.i a.j ((code a.c).stamp f)

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One prime radix for a finite family of address changes

The choices of the elementary matrices, their coefficient encodings, and the
nonzero diagonal scalings precede the choice of field width. Their evaluated
product matches every entry of the original rational matrix via P192 tokens.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix IntegerMultiplication.Port Finset

variable {I : Type} [DecidableEq I] [Fintype I] {b : ℕ}

omit [Fintype I] in
theorem token_transvection (code : ℚ → Pinpoint b) (f : ℕ)
    (a : TransvectionStruct I ℚ) (hc : Token a.c ((code a.c).stamp f)) :
    MatrixToken a.toMatrix (encodedTransvection code f a) := by
  intro i j
  change Token (((1 : Matrix I I ℚ) i j) + (Matrix.single a.i a.j a.c i j))
    (((1 : Matrix I I (Tower b f)) i j) + (Matrix.single a.i a.j ((code a.c).stamp f) i j))
  apply (MatrixToken.one i j).add
  by_cases h : a.i = i ∧ a.j = j
  · simpa only [Matrix.single_apply, ite_eq_left h] using hc
  · simpa only [Matrix.single_apply, ite_eq_right h] using (Token.zero : Token 0 (0 : Tower b f))

omit [Fintype I] in
theorem token_diagonal (D : I → ℚ) (d : I → Span b) (f : ℕ)
    (h : ∀ i, Token (D i) ((d i).land f)) :
    MatrixToken (diagonal D) (diagonal fun i => (d i).land f) := by
  intro i j
  by_cases eq : i = j
  · subst j; simpa using h i
  · simpa [diagonal_apply,eq] using (Token.zero : Token 0 (0 : Tower b f))

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving a star centre to an extreme physical field

The H wing precedes the N wing, with both wings ordered by the supplied field
rank. One interchange moves an occupied centre to either extreme of any
finite set of selected positions, exchanging the two occupied fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port

variable {I J : Type} [Finite I] [DecidableEq J]

noncomputable def physicalKey (rank : J → ℕ) (s : Spot J) : Bool ×ₗ ℕ :=
  toLex (s.1, rank s.2)

omit [DecidableEq J] in
theorem physicalKey_injective {rank : J → ℕ} (hr : Function.Injective rank) :
    Function.Injective (physicalKey rank) := by
  intro a b h
  have e := toLex.injective h
  exact Prod.ext (congrArg (Prod.fst : Bool × ℕ → Bool) e) (hr (congrArg (Prod.snd : Bool × ℕ → ℕ) e))

omit [Finite I] in
theorem swap_other_slot {slot : I → Spot J} (hs : Function.Injective slot)
    (i₀ e i : I) (hi : i ≠ i₀) :
    ∃ j ≠ e, Equiv.swap (slot i₀) (slot e) (slot i) = slot j := by
  by_cases he : i = e
  · subst i
    exact ⟨i₀, hi.symm, Equiv.swap_apply_right ..⟩
  · exact ⟨i, he, Equiv.swap_apply_of_ne_of_ne (hs.ne hi) (hs.ne he)⟩

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical positions for a shared rectangle layout

Both wings of a node have `a` reserve fields, `m` main fields, and `a` more
reserve fields. For one query we place the `c` common-complement coordinates
in the first wing, one main coordinate in each wing, and the `e` difference
coordinates in the final reserve of the second wing. The other fields retain
their positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSlots

open IntegerMultiplication.Port

variable {a c e m : ℕ}

theorem lateReserve_injective (hce : c + e = a) :
    Function.Injective (lateReserve (m := m) hce) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

end InterchangeSlots

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specialization of address bijections

The source, destination and common rectangle layouts may use different ordered
sets of coordinates. Both matrices of a rational coordinate equivalence are
recorded in the coefficient catalog. Their reduced matrices act inversely at
every width; identities of compositions descend to the resulting bijections.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix IntegerMultiplication.Port

section Matrix

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] {R : Type} [CommRing R]

/-- Specializations of an address bijection preserve both its forward and inverse
matrices. Inverses are therefore available over the possibly nonfield residue ring. -/
structure AddressToken (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (e' : (I → R) ≃ₗ[R] (J → R)) : Prop where
  forward : MatrixToken (addressMatrix e) (addressMatrix e')
  backward : MatrixToken (addressMatrix e.symm) (addressMatrix e'.symm)

namespace AddressToken

theorem unique {e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)} {a b : (I → R) ≃ₗ[R] (J → R)}
    (ha : AddressToken e a) (hb : AddressToken e b) : a = b := by
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.toMatrix'.injective (ha.forward.unique hb.forward)

theorem symm {e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)} {a : (I → R) ≃ₗ[R] (J → R)}
    (h : AddressToken e a) : AddressToken e.symm a.symm :=
  ⟨h.backward, h.forward⟩

theorem trans {a : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)} {b : (J → ℚ) ≃ₗ[ℚ] (K → ℚ)}
    {a' : (I → R) ≃ₗ[R] (J → R)} {b' : (J → R) ≃ₗ[R] (K → R)}
    (ha : AddressToken a a') (hb : AddressToken b b') : AddressToken (a.trans b) (a'.trans b') := by
  constructor
  · simpa only [addressMatrix_trans] using hb.forward.mul ha.forward
  · change MatrixToken (addressMatrix (b.symm.trans a.symm)) (addressMatrix (b'.symm.trans a'.symm))
    simpa only [addressMatrix_trans] using ha.backward.mul hb.backward

/-- Relabelling coordinates, including a single query-pair swap, requires
no restrictions on the radix. -/
theorem coordinate (σ : I ≃ J) :
    AddressToken (LinearEquiv.funCongrLeft ℚ ℚ σ) (LinearEquiv.funCongrLeft R R σ) := by
  constructor <;> intro i j
  · by_cases h : (σ i) = j
    · simpa [addressMatrix, Pi.single_apply, h] using (Token.unit : Token 1 (1 : R))
    · simpa [addressMatrix, Pi.single_apply, h] using (Token.zero : Token 0 (0 : R))
  · by_cases h : σ.symm i = j
    · simpa [addressMatrix, Pi.single_apply, h] using (Token.unit : Token 1 (1 : R))
    · simpa [addressMatrix, Pi.single_apply, h] using (Token.zero : Token 0 (0 : R))

theorem refl : AddressToken (LinearEquiv.refl ℚ (I → ℚ)) (LinearEquiv.refl R (I → R)) := by
  have h : MatrixToken (addressMatrix (LinearEquiv.refl ℚ (I → ℚ)))
      (addressMatrix (LinearEquiv.refl R (I → R))) := by
    simpa only [addressMatrix, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] using
      (MatrixToken.one (R := R) (I := I))
  exact ⟨h, h⟩

end AddressToken

/-- Reduced forward and backward matrices define a two-sided coordinate equivalence. -/
noncomputable def specializeAddress (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) {F : Matrix J I R} {B : Matrix I J R}
    (hf : MatrixToken (addressMatrix e) F) (hb : MatrixToken (addressMatrix e.symm) B) :
    (I → R) ≃ₗ[R] (J → R) :=
  LinearEquiv.ofLinearMap F.toLin' B.toLin'
    (by
      have h := hf.mul hb
      have hQ : addressMatrix e * addressMatrix e.symm = 1 := addressMatrix_inv_mul e.symm
      rw [hQ] at h
      rw [← Matrix.toLin'_mul, h.unique MatrixToken.one]
      exact Matrix.toLin'_one)
    (by
      have h := hb.mul hf
      rw [addressMatrix_inv_mul e] at h
      rw [← Matrix.toLin'_mul, h.unique MatrixToken.one]
      exact Matrix.toLin'_one)

@[simp] theorem specializeAddress_apply (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) {F : Matrix J I R} {B : Matrix I J R}
    (hf : MatrixToken (addressMatrix e) F) (hb : MatrixToken (addressMatrix e.symm) B) (v : I → R) :
    specializeAddress e hf hb v = F *ᵥ v := rfl

theorem specializeAddress_token (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) {F : Matrix J I R} {B : Matrix I J R}
    (hf : MatrixToken (addressMatrix e) F) (hb : MatrixToken (addressMatrix e.symm) B) :
    AddressToken e (specializeAddress e hf hb) := by
  constructor
  · change MatrixToken _ (LinearMap.toMatrix' F.toLin')
    simpa only [LinearMap.toMatrix'_toLin'] using hf
  · change MatrixToken _ (LinearMap.toMatrix' B.toLin')
    simpa only [LinearMap.toMatrix'_toLin'] using hb

/-- Rational entries that a single stored equivalence needs, in both directions. -/
noncomputable def addressCoefficients (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) : Finset ℚ :=
  (Finset.univ.image fun ij : J × I => addressMatrix e ij.1 ij.2) ∪
    (Finset.univ.image fun ij : I × J => addressMatrix e.symm ij.1 ij.2)

theorem addressCoefficients_tokens (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (eval : ℚ → R)
    (h : ∀ q ∈ addressCoefficients e, Token q (eval q)) :
    MatrixToken (addressMatrix e) ((addressMatrix e).map eval) ∧
    MatrixToken (addressMatrix e.symm) ((addressMatrix e.symm).map eval) := by
  constructor <;> intro i j
  · exact h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩))
  · exact h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩))

end Matrix

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLocalWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A zero-price endpoint change in the original P192 slot order

The two main fields lie between the early complement and the late
differences. Thus the local endpoint matrix already has its unit lower
triangular order in the complete physical address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open IntegerMultiplication.Port NearSquareRoot.Interchange NearSquareRoot.InterchangeSlots

variable {a c e m : ℕ}

theorem addressMatrix_endpointAddress {R : Type*} [CommRing R] {b : ℕ}
    (G : Matrix (Fin b) (Fin c) R) (D : Matrix (Fin e) (Fin b) R) :
    addressMatrix (endpointAddress G D) = endpointMatrix G D :=
  LinearMap.toMatrix'_toLin' _

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRectangle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared label transfers for interchange

The rank part of a query uses selected *actual* rows and columns. This matters
for routing: only these rows and columns have the rectangle incidence bounds.
All the sums below use the same common address at both occurrences of a source.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open scoped BigOperators

variable {K L : Type*} [Field K] [Fintype L]

variable {B E : Type*} [Fintype B] [AddCommGroup E] [Module K E]
variable [DecidableEq L]

/-- The label matrix is the diagonal plus the sum of the directed rectangles.
For a disjoint partition of the off-diagonal support every entry is zero or one. -/
noncomputable def rectangleMatrix (r : B → Rectangle L) : Matrix L L K :=
  Matrix.of fun w v => (if w = v then 1 else 0) +
    ∑ b, if w ∈ (r b).destinations ∧ v ∈ (r b).sources then 1 else 0

omit [Fintype L] in
/-- Identify the matrix of an exact disjoint off-diagonal rectangle partition
with the Boolean label matrix, over any characteristic. -/
theorem rectangleMatrix_of_partition (r : B → Rectangle L) (edges : L → L → Prop)
    [DecidableRel edges]
    (cover : ∀ w v, edges w v ↔ ∃ b, w ∈ (r b).destinations ∧ v ∈ (r b).sources)
    (offDiag : ∀ w, ¬ edges w w)
    (disjoint : ∀ w v b c, w ∈ (r b).destinations → v ∈ (r b).sources →
      w ∈ (r c).destinations → v ∈ (r c).sources → b = c) :
    rectangleMatrix (K := K) r = Matrix.of fun w v => if w = v ∨ edges w v then 1 else 0 := by
  classical
  ext w v
  simp only [rectangleMatrix, Matrix.of_apply]
  by_cases h : edges w v
  · obtain ⟨b, hw, hv⟩ := (cover w v).1 h
    have hne : w ≠ v := by rintro rfl; exact offDiag w h
    rw [Fintype.sum_eq_single b (fun c hc => ite_eq_right (fun ⟨hw', hv'⟩ =>
      hc (disjoint w v c b hw' hv' hw hv)))]
    simp [hne, h, hw, hv]
  · have hnone (b : B) : ¬(w ∈ (r b).destinations ∧ v ∈ (r b).sources) :=
      fun hb => h ((cover w v).2 ⟨b, hb⟩)
    simp [hnone, h]

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeLabelRectangles
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rectangle partition of the two-level Hamming matrix

The alphabet `Fin (2^k)` used in the rank proof is identified with its binary
digits. Each directed rectangle of bit-string labels then determines finite
source and destination sets in the label space of `hammingLabelMatrix`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open scoped Classical

variable {p k : ℕ}

noncomputable def binaryLetter (k : ℕ) : Fin (2 ^ k) ≃ LetterRectangles.Letter k :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finTwoEquiv)

noncomputable def binaryWord (p k : ℕ) : Word p (2 ^ k) ≃ FarRectangles.Word (2 * p - 1) k :=
  Equiv.piCongrRight fun _ => binaryLetter k

noncomputable def binaryLabel (p k : ℕ) : Label p (2 ^ k) ≃ FarRectangles.Label (2 * p - 1) k :=
  Equiv.piCongrRight fun _ => binaryWord p k

theorem word_dist (x y : Word p (2 ^ k)) :
    hammingDist (binaryWord p k x) (binaryWord p k y) = hammingDist x y :=
  hammingDist_comp (fun _ => binaryLetter k) (fun _ => (binaryLetter k).injective)

theorem label_dist (x y : Label p (2 ^ k)) :
    hammingDist (binaryLabel p k x) (binaryLabel p k y) = hammingDist x y :=
  hammingDist_comp (fun _ => binaryWord p k) (fun _ => (binaryWord p k).injective)

/-- Index of a directed rectangle of the `hammingLabelMatrix` label space. -/
noncomputable abbrev HammingRectangleKey (p k : ℕ) (hp : 0 < p) := FarRectangles.LabelKey (2 * p - 1) p k hp

theorem edges_binary_iff (x y : Label p (2 ^ k)) :
    (hammingDist (binaryLabel p k x) (binaryLabel p k y) = p ∧
      ∀ i, (binaryLabel p k x) i ≠ (binaryLabel p k y) i →
        hammingDist ((binaryLabel p k x) i) ((binaryLabel p k y) i) = p) ↔ Edges p x y := by
  change (_ ∧ ∀ i, binaryWord p k (x i) ≠ binaryWord p k (y i) →
    hammingDist (binaryWord p k (x i)) (binaryWord p k (y i)) = p) ↔ _
  simp only [label_dist, word_dist, ne_eq, Equiv.apply_eq_iff_eq, Edges]

/-- Actual labels on a given side of a rectangle. -/
noncomputable def labelsOn {hp : 0 < p} (side : Bool) (r : HammingRectangleKey p k hp) :
    Finset (Label p (2 ^ k)) :=
  Finset.univ.filter fun x => FarRectangles.LabelIncident side r (binaryLabel p k x)

theorem labelsOn_iff {hp : 0 < p} {r : HammingRectangleKey p k hp}
    {side : Bool} {x : Label p (2 ^ k)} :
    x ∈ labelsOn side r ↔ FarRectangles.LabelIncident side r (binaryLabel p k x) := by
  simp only [labelsOn, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The same rectangle index is used for the source and destination sets. -/
noncomputable def hammingRectangle {hp : 0 < p} (r : HammingRectangleKey p k hp) :
    Rectangle (Label p (2 ^ k)) := ⟨labelsOn false r, labelsOn true r⟩

theorem edges_unique (hp : 0 < p) (x y : Label p (2 ^ k)) :
    Edges p x y ↔ ∃! r : HammingRectangleKey p k hp, x ∈ labelsOn false r ∧ y ∈ labelsOn true r := by
  rw [← edges_binary_iff]
  simpa only [labelsOn_iff] using
    FarRectangles.label_supported_iff_unique hp (binaryLabel p k x) (binaryLabel p k y)

theorem edges_of_cross {hp : 0 < p} {r : HammingRectangleKey p k hp}
    {x y : Label p (2 ^ k)} (hx : x ∈ labelsOn false r) (hy : y ∈ labelsOn true r) :
    Edges p x y := (edges_binary_iff x y).mp
      (FarRectangles.label_supported_of_incident (labelsOn_iff.mp hx) (labelsOn_iff.mp hy))

/-- Exact matrix identity over the same field and the same label set as the rank
bound. The rows index destinations and the columns index sources. -/
theorem rectangleMatrix_hammingRectangle (p k : ℕ) [Fact p.Prime] :
    rectangleMatrix (hammingRectangle (p := p) (k := k) (hp := (Fact.out : p.Prime).pos)) =
      hammingLabelMatrix p (2 ^ k) := by
  let hp := (Fact.out : p.Prime).pos
  calc
    rectangleMatrix (K := ZMod p) (hammingRectangle (hp := hp) (k := k)) =
        Matrix.of (fun w v : Label p (2 ^ k) => if w = v ∨ Edges p w v then 1 else 0) := by
      apply rectangleMatrix_of_partition (K := ZMod p) (hammingRectangle (hp := hp) (k := k)) (Edges (k := k) p)
      · intro w v
        constructor
        · intro h
          have h' := ((edges_unique hp v w).mp (edges_symm h)).exists
          exact h'.imp fun _ h => h.symm
        · rintro ⟨r, hwr, hvr⟩
          exact edges_symm (edges_of_cross hvr hwr)
      · intro w h
        have hn := h.1
        exact hp.ne (by simpa using hn)
      · intro w v b c hwb hvb hwc hvc
        have hu := (edges_unique hp v w).mp (edges_of_cross hvb hwb)
        exact hu.unique ⟨hvb, hwb⟩ ⟨hvc, hwc⟩
    _ = hammingLabelMatrix p (2 ^ k) := by
      ext w v
      simp only [hammingLabelMatrix, Edges, Matrix.of_apply]
      split_ifs with h <;> simp [h]


/-- Crossing a rectangle supplies exactly `p` far coordinates. -/
theorem count_hammingRectangle_cross {hp : 0 < p} {r : HammingRectangleKey p k hp}
    {x y : Label p (2 ^ k)} (hx : x ∈ (hammingRectangle r).sources)
    (hy : y ∈ (hammingRectangle r).destinations) :
    (Finset.univ.filter fun i => hammingDist (x i) (y i) = p).card = p := by
  have h := FarRectangles.count_far_across (labelsOn_iff.mp hx) (labelsOn_iff.mp hy)
  simpa only [binaryLabel, Equiv.piCongrRight_apply, Pi.map_apply, word_dist] using h

/-- Within either side all inner pairs avoid Hamming distance `p`. -/
theorem count_hammingRectangle_same {hp : 0 < p} {r : HammingRectangleKey p k hp}
    {x y : Label p (2 ^ k)} {side : Bool} (hx : x ∈ labelsOn side r) (hy : y ∈ labelsOn side r) :
    (Finset.univ.filter fun i => hammingDist (x i) (y i) = p).card = 0 := by
  have h := FarRectangles.count_far_same_side (labelsOn_iff.mp hx) (labelsOn_iff.mp hy)
  simpa only [binaryLabel, Equiv.piCongrRight_apply, Pi.map_apply, word_dist] using h

/-- The number of incident rectangles for a numerical label on either side. -/
theorem card_hammingRectangle_incident_le (hp : 0 < p) (side : Bool) (x : Label p (2 ^ k)) :
    Fintype.card {r : HammingRectangleKey p k hp // x ∈ labelsOn side r} ≤
      (2 * p - 1).choose p * ((2 * p - 1).choose p * (2 ^ k * k ^ (p - 1))) ^ p := by
  refine (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => labelsOn_iff)).le.trans ?_
  exact FarRectangles.card_label_incident_le hp side (binaryLabel p k x)

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calls in one batched interchange

The stage count, rank fraction, label dimension, incidence bound and repair fraction
are kept separate. The scale `s` is `p²` in the label construction, the dimension
exponent `d` is `2p-1`, and `j` is `p`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter
open scoped Topology

/-- For all sufficiently large batch parameters `m`, the sum of the address changes
used by the stages and those used by spectral repair is at most `m^γ` per row.
All constants in the individual upper bounds may be enlarged to one common `K ≥ 1`.
The two hypotheses involving `q` express the choice of a power of two at scale
`m^(1/s)`. The rank and repair fractions are normalized by the number of labels
and the number of rows per label respectively. -/
theorem eventually_interchange_stage_calls (s d j : ℕ) (hs : 0 < s) (γ K : ℝ)
    (hK : 1 ≤ K) (hγ : 1 / 2 + ((d : ℝ) + j) / s < γ) :
    ∀ᶠ m : ℝ in atTop, ∀ (q : ℝ) (stages dim inc : ℕ) (rankFrac repairFrac : ℝ),
      1 ≤ q → m ≤ q ^ s → q ≤ 2 * m ^ (s : ℝ)⁻¹ →
      (stages : ℝ) ≤ K * Real.sqrt (m * (1 + Real.log m)) →
      (dim : ℝ) ≤ K * q ^ d →
      (inc : ℝ) ≤ K * q ^ j * (1 + Real.log q) ^ s →
      0 ≤ rankFrac → q ^ s * rankFrac ≤ K →
      0 ≤ repairFrac → 2 * m ^ 3 * repairFrac ≤ 1 →
      (stages : ℝ) * (K * dim * (1 + inc) * (1 + m * rankFrac)) +
          4 * m * repairFrac ≤ m ^ γ := by
  have hK0 : 0 ≤ K := by linarith
  let A := K ^ 3 * (1 + K) ^ 2 * (2 : ℝ) ^ (s + d + j)
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_logSlack (A + 2) (by positivity) (s + 1) hγ] with m hm hslack
  intro q stages dim inc rankFrac repairFrac hq hms hqroot hst hD hinc hr hrank hrep hrepair
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  let L := 1 + Real.log m
  have hL : 1 ≤ L := by dsimp [L] <;> linarith [Real.log_nonneg hm]
  have hL0 : 0 ≤ L := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog : 1 + Real.log q ≤ 2 * L := by
    have hroot : m ^ (s : ℝ)⁻¹ ≤ m := by
      convert Real.rpow_le_rpow_of_exponent_le hm (inv_le_one_of_one_le₀ hs') using 1
      all_goals try with_reducible_and_instances rfl
      rw [Real.rpow_one]
    have hq' : q ≤ 2 * m := hqroot.trans (by gcongr)
    have hb := Real.log_le_log hq0 hq'
    rw [Real.log_mul (by norm_num) hm0.ne'] at hb
    have h2 := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    dsimp [L] <;> linarith [Real.log_nonneg hm]
  have hst' : (stages : ℝ) ≤ K * m ^ (1 / 2 : ℝ) * L := by
    rw [Real.sqrt_mul hm0.le] at hst
    rw [← Real.sqrt_eq_rpow, mul_assoc]
    exact hst.trans (by gcongr; exact Real.sqrt_le_self_iff.mpr (Or.inr hL))
  have hproduct : 1 ≤ q ^ j * (2 * L) ^ s :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ (by linarith))
  have hinc' : 1 + (inc : ℝ) ≤ (1 + K) * (q ^ j * (2 * L) ^ s) := by
    have hi' : (inc : ℝ) ≤ K * q ^ j * (2 * L) ^ s := hinc.trans (by
      gcongr; linarith [Real.log_nonneg hq])
    linarith
  have hr' : 1 + m * rankFrac ≤ 1 + K := by
    linarith [mul_le_mul_of_nonneg_right hms hr]
  have hrepair' : 4 * m * repairFrac ≤ 2 := by
    have hm' : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1), mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
    linarith [mul_le_mul_of_nonneg_right hm' hrep]
  let β := 1 / 2 + ((d : ℝ) + j) / s
  have hβ : 0 ≤ β := by dsimp [β] <;> positivity
  have hqh : q ^ (d + j) ≤ (2 : ℝ) ^ (d + j) * m ^ (((d : ℝ) + j) / s) := by
    calc
      _ ≤ (2 * m ^ (s : ℝ)⁻¹) ^ (d + j) := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (m ^ (s : ℝ)⁻¹), ← Real.rpow_mul hm0.le]
        push_cast
        congr 2
        ring
  have hmain : (stages : ℝ) * (K * dim * (1 + inc) * (1 + m * rankFrac)) ≤
      A * L ^ (s+1) * m ^ β := by
    calc
      _ ≤ (K * m ^ (1 / 2 : ℝ) * L) *
          (K * (K * q ^ d) * ((1 + K) * (q ^ j * (2 * L) ^ s)) * (1 + K)) := by
            gcongr
      _ = K ^ 3 * (1 + K) ^ 2 * (2 : ℝ) ^ s * L ^ (s+1) *
          m ^ (1 / 2 : ℝ) * q ^ (d+j) := by rw [mul_pow, pow_succ, pow_add]; ring
      _ ≤ K ^ 3 * (1 + K) ^ 2 * (2 : ℝ) ^ s * L ^ (s+1) *
          m ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (d+j) * m ^ (((d : ℝ) + j) / s)) := by gcongr
      _ = _ := by dsimp [A, β]; rw [Real.rpow_add hm0]; simp only [pow_add] <;> ring
  have habsorb : 1 ≤ L ^ (s+1) * m ^ β :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (Real.one_le_rpow hm hβ)
  calc
    _ ≤ A * L ^ (s+1) * m ^ β + 2 := add_le_add hmain hrepair'
    _ ≤ (A + 2) * L ^ (s+1) * m ^ β := by linarith
    _ ≤ _ := hslack

/-- Choose the label radix for each sufficiently large natural `m`. The stage budget
counts calls on all streams: `R*N` is the batch size, `r` is the rank on the `N`
labels, and `defect` bounds the number of rows requiring spectral repair per label.
The final inequality is the stage count plus every repair call. -/
theorem eventually_interchange_batch_budget_with_power (p : ℕ) (hp : 0 < p) (γ K : ℝ)
    (hK : 1 ≤ K) (hγ : 1 / 2 + (3 * p - 1) / (p : ℝ) ^ 2 < γ) :
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ,
      let q := (2 : ℝ) ^ k
      (m : ℝ) ≤ q ^ (p^2) ∧ q ≤ 2 * (m : ℝ) ^ ((p^2 : ℕ) : ℝ)⁻¹ ∧
      ∀ (stages dim inc r N defect R : ℕ), 0 < N → 0 < R →
        (stages : ℝ) ≤ K * Real.sqrt (m * (1 + Real.log m)) →
        (dim : ℝ) ≤ K * q ^ (2*p-1) →
        (inc : ℝ) ≤ K * q ^ p * (1 + Real.log q) ^ (p^2) →
        q ^ (p^2) * r ≤ K * N → 2 * m ^ 3 * defect ≤ R →
        (stages : ℝ) * (K * R * dim * (1 + inc) * (N + (m : ℝ) * r)) +
          4 * (m : ℝ) * defect * N ≤ (R : ℝ) * N * (m : ℝ) ^ γ := by
  have hs : 0 < p ^ 2 := pow_pos hp _
  have he : 1 / 2 + (((2*p-1 : ℕ) : ℝ) + p) / ((p^2 : ℕ) : ℝ) < γ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*p), Nat.cast_pow]
    push_cast
    convert hγ using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hbudget := eventually_interchange_stage_calls (p^2) (2*p-1) p hs γ K hK he
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbudget,
    eventually_ge_atTop (1 : ℕ)] with m hb hm
  obtain ⟨k, _, hlow, hupp, _⟩ := exists_interchange_label_power (m : ℝ) (by exact_mod_cast hm)
    (p^2) hs
  refine ⟨k, hlow, hupp, ?_⟩
  intro stages dim inc r N defect R hN hR hst hd hi hr hrepair
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hr' : ((2 : ℝ) ^ k) ^ (p^2) * (r / (N : ℝ)) ≤ K := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hN').mpr hr
  have hdef : 2 * (m : ℝ)^3 * (defect / (R : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hR', one_mul]
    exact_mod_cast hrepair
  have hb' := hb ((2 : ℝ)^k) stages dim inc (r / (N : ℝ)) (defect / (R : ℝ))
    (one_le_pow₀ (by norm_num)) hlow hupp hst hd hi (by positivity) hr' (by positivity) hdef
  calc
    _ = (R : ℝ) * N *
          ((stages : ℝ) * (K * dim * (1 + inc) * (1 + (m : ℝ) * (r / (N : ℝ)))) +
            4 * (m : ℝ) * (defect / (R : ℝ))) := by
              field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by positivity)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeLabelBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The stage budget for the explicit Hamming rectangle family

All four parameters in the transfer count are the actual quantities of the
constructed family: the size of its label set, its modular rank, the largest
local rectangle incidence, and the dimension of the rational address space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Filter

/-- Number of incident rectangles at a specified endpoint. -/
noncomputable def endpointIncidence (p k : ℕ) (hp : 0 < p) (z : Bool × Label p (2^k)) : ℕ :=
  Fintype.card {r : HammingRectangleKey p k hp // z.2 ∈ labelsOn z.1 r}

/-- Maximum incidence, counting both source and destination endpoints. -/
noncomputable def labelIncidence (p k : ℕ) (hp : 0 < p) : ℕ :=
  Finset.univ.sup (endpointIncidence p k hp)

theorem le_labelIncidence (p k : ℕ) (hp : 0 < p) (side : Bool) (x : Label p (2^k)) :
    endpointIncidence p k hp (side,x) ≤ labelIncidence p k hp :=
  Finset.le_sup (s := Finset.univ) (f := endpointIncidence p k hp) (Finset.mem_univ (side,x))

theorem incidence_nat_bound (p k : ℕ) (hp : 0 < p) :
    labelIncidence p k hp ≤ ((2*p-1).choose p)^(p+1) * (2^k)^p * (k+1)^(p^2) := by
  apply Finset.sup_le
  intro z _
  refine (card_hammingRectangle_incident_le hp z.1 z.2).trans ?_
  rw [show p^2 = p*p from pow_two p]
  calc
    _ = ((2*p-1).choose p)^(p+1) * (2^k)^p * k^((p-1)*p) := by
      simp only [mul_pow, pow_succ, pow_mul]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right p (Nat.sub_le _ _))))

theorem incidence_real_bound (p k : ℕ) (hp : 0 < p) :
    (labelIncidence p k hp : ℝ) ≤ incidenceCoefficient p *
      ((2 : ℝ)^k)^p * (1+Real.log ((2 : ℝ)^k))^(p^2) := by
  have hi := Nat.cast_le (α := ℝ).mpr (incidence_nat_bound p k hp)
  push_cast at hi
  refine hi.trans ?_
  have hk : (k : ℝ) + 1 ≤ 2 * (1+Real.log ((2 : ℝ)^k)) := by
    rw [Real.log_pow]
    have hl : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  calc
    _ ≤ (((2*p-1).choose p : ℕ) : ℝ)^(p+1) * ((2 : ℝ)^k)^p *
          (2*(1+Real.log ((2 : ℝ)^k)))^(p^2) := by gcongr
    _ = _ := by rw [mul_pow]; unfold incidenceCoefficient; ring

/-- The actual family fits the per-stream `m^γ` call budget once the stage
and spectral-defect counts satisfy the simultaneous-repair theorem. -/
theorem eventually_hamming_batch_budget (p : ℕ) [Fact p.Prime] (γ B : ℝ)
    (hγ : 1/2 + (3*p-1) / (p : ℝ)^2 < γ) :
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ,
      let q := 2^k
      let N := Fintype.card (Label p q)
      let r := (hammingLabelMatrix p q).rank
      let D := Fintype.card (GramIndex (2*p-1) (Word p q))
      let inc := labelIncidence p k (Fact.out : p.Prime).pos
      (m : ℝ) ≤ ((q : ℕ) : ℝ) ^ (p^2) ∧
      ((q : ℕ) : ℝ) ≤ 2 * (m : ℝ)^((p^2 : ℕ) : ℝ)⁻¹ ∧
      ∀ stages R defect : ℕ, 0 < R →
        (stages : ℝ) ≤ B * Real.sqrt (m * (1+Real.log m)) →
        2 * m^3 * defect ≤ R →
        (stages : ℝ) * (B * R * D * (1+inc) * (N + (m : ℝ)*r)) +
          4*(m : ℝ)*defect*N ≤ (R : ℝ)*N*(m : ℝ)^γ := by
  let h := 2*p-1
  let c := (1+h^(p-1))^(p^2)
  let K := max 1 (max B (max ((2+h : ℕ) : ℝ) (max (incidenceCoefficient p) (c : ℝ))))
  have hK : 1 ≤ K := le_max_left ..
  have hbK : B ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hdK : ((2+h : ℕ) : ℝ) ≤ K :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hiK : incidenceCoefficient p ≤ K :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hrK : (c : ℝ) ≤ K :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hp := (Fact.out : p.Prime).pos
  filter_upwards [eventually_interchange_batch_budget_with_power p hp γ K hK hγ] with m hm
  obtain ⟨k, hlow, hupp, hbudget⟩ := hm
  refine ⟨k, ?_⟩
  dsimp only
  refine ⟨by simpa using hlow, by simpa using hupp, ?_⟩
  intro stages R defect hR hst hdef
  let q := 2^k
  let qr := (2:ℝ)^k
  have hQ : 1 ≤ q := Nat.one_le_two_pow
  have hcast : (q : ℝ) = qr := by simp [q,qr]
  let N := Fintype.card (Label p q)
  let r := (hammingLabelMatrix p q).rank
  let D := Fintype.card (GramIndex h (Word p q))
  let inc := labelIncidence p k hp
  have hN : 0 < N := by dsimp [N]; rw [card_label]; positivity
  have hs' : (stages : ℝ) ≤ K * Real.sqrt (m * (1+Real.log m)) := hst.trans (by gcongr)
  have hd : (D : ℝ) ≤ K * qr^h := by
    have h' : D ≤ (2+h) * q^h := by
      dsimp only [D]
      rw [card_gramIndex, card_word, Nat.add_mul]
      gcongr
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < q) _)
    calc
      _ ≤ (((2+h : ℕ) : ℝ)) * qr^h  := by rw [← hcast]; exact_mod_cast h'
      _ ≤ _ := by gcongr
  have hi : (inc : ℝ) ≤ K*qr^p*(1+Real.log qr)^(p^2) :=
    (incidence_real_bound p k hp).trans (by
      dsimp [qr]
      gcongr
      exact pow_nonneg (by linarith [Real.log_nonneg (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2))]) _)
  have hr : qr^(p^2)*r ≤ K*N := by
    have hr' : q^(p^2)*r ≤ c*N := by
      rw [Nat.mul_comm _ r]
      exact hammingLabelMatrix_rank_saving p q (by omega)
    calc
      _ ≤ (c : ℝ)*N  := by rw [← hcast]; exact_mod_cast hr'
      _ ≤ _ := by gcongr
  have huse := hbudget stages D inc r N defect R hN hR hs' hd hi hr hdef
  change (stages : ℝ) * (B*R*D*(1+(inc : ℝ))*((N : ℝ)+(m : ℝ)*r)) + 4*(m : ℝ)*defect*N ≤ _
  apply le_trans _ huse
  gcongr

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLedger
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recursive calls for the shared sum-of-swaps stage

An endpoint conversion is prepared once per occupied label-rectangle incidence
and input row. Inside a query, each selected matrix row uses its singleton and
its incident destination rectangles; each selected column uses its singleton
and its incident source rectangles. The rectangle sizes themselves do not
multiply the number of paid conversions in a query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageLedger

variable {L B S : Type*} [DecidableEq L] [Fintype B]

variable [Fintype L] [Fintype S]

theorem card_endpoint (r : B → Rectangle L) (side : Bool) :
    Fintype.card (Endpoint r side) = ∑ v : L, Fintype.card (Incident r side v) :=
  Fintype.card_sigma

omit [Fintype L] in
theorem card_rankTerm (r : B → Rectangle L) (side : Bool) (sel : S → L) :
    Fintype.card (RankTerm r side sel) = ∑ s : S, (Fintype.card (Incident r side (sel s)) + 1) := by
  simp [RankTerm, Fintype.card_sigma, Fintype.card_option]

theorem card_endpoint_le (r : B → Rectangle L) (side : Bool) {inc : ℕ}
    (h : ∀ v, Fintype.card (Incident r side v) ≤ inc) :
    Fintype.card (Endpoint r side) ≤ Fintype.card L * inc := by
  rw [card_endpoint]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)

omit [Fintype L] in
theorem card_rankTerm_le (r : B → Rectangle L) (side : Bool) (sel : S → L) {inc : ℕ}
    (h : ∀ v, Fintype.card (Incident r side v) ≤ inc) :
    Fintype.card (RankTerm r side sel) ≤ Fintype.card S * (1+inc) := by
  rw [card_rankTerm]
  simpa [Nat.add_comm] using Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => Nat.add_le_add_right (h (sel s)) 1)

variable {Row Query : Type*} [Fintype Row] [Fintype Query]

/-- Sum of the four operation families over their exact occupied indices. -/
noncomputable def stageCalls (r : B → Rectangle L) (I J : S → L)
    (prepare : Row × Endpoint r false → ℕ) (restore : Row × Endpoint r true → ℕ)
    (gather : Query × Row × RankTerm r true I → ℕ)
    (distribute : Query × Row × RankTerm r false J → ℕ) : ℕ :=
  ((∑ a, prepare a) + ∑ a, restore a) + ((∑ a, gather a) + ∑ a, distribute a)

/-- The prepared reserves are charged only at stage entry/exit. The possibly
different price cap for per-query changes multiplies just the selected rank. -/
theorem stageCalls_le (r : B → Rectangle L) (I J : S → L) {inc K₁ K₂ : ℕ}
    (hinc : ∀ side v, Fintype.card (Incident r side v) ≤ inc)
    (prepare : Row × Endpoint r false → ℕ) (restore : Row × Endpoint r true → ℕ)
    (gather : Query × Row × RankTerm r true I → ℕ)
    (distribute : Query × Row × RankTerm r false J → ℕ)
    (hp : ∀ a, prepare a ≤ K₁) (ht : ∀ a, restore a ≤ K₁)
    (hg : ∀ a, gather a ≤ K₂) (hd : ∀ a, distribute a ≤ K₂) :
    stageCalls r I J prepare restore gather distribute ≤
      2 * Fintype.card Row * Fintype.card L * inc * K₁ +
      2 * Fintype.card Query * Fintype.card Row * Fintype.card S * (1+inc) * K₂ := by
  have h₁ := card_endpoint_le r false (hinc false)
  have h₂ := card_endpoint_le r true (hinc true)
  have h₃ := card_rankTerm_le r true I (hinc true)
  have h₄ := card_rankTerm_le r false J (hinc false)
  have hs := add_le_add (add_le_add (sum_price prepare hp) (sum_price restore ht))
    (add_le_add (sum_price gather hg) (sum_price distribute hd))
  simp only [Fintype.card_prod] at hs
  refine hs.trans ?_
  calc
    _ ≤ (_ * (Fintype.card L * inc) * K₁ + _ * (Fintype.card L * inc) * K₁) +
        (_ * (_ * (Fintype.card S * (1+inc))) * K₂ + _ * (_ * (Fintype.card S * (1+inc))) * K₂) :=
      add_le_add (add_le_add (by gcongr) (by gcongr)) (add_le_add (by gcongr) (by gcongr))
    _ = _ := by ring

/-- Budget in the factored form used by the batch recurrence. -/
theorem stageCalls_le_factored (r : B → Rectangle L) (I J : S → L) {inc K : ℕ}
    (hinc : ∀ side v, Fintype.card (Incident r side v) ≤ inc)
    (prepare : Row × Endpoint r false → ℕ) (restore : Row × Endpoint r true → ℕ)
    (gather : Query × Row × RankTerm r true I → ℕ)
    (distribute : Query × Row × RankTerm r false J → ℕ)
    (hp : ∀ a, prepare a ≤ K) (ht : ∀ a, restore a ≤ K)
    (hg : ∀ a, gather a ≤ K) (hd : ∀ a, distribute a ≤ K) :
    stageCalls r I J prepare restore gather distribute ≤
      2*K*Fintype.card Row*(1+inc)*(Fintype.card L + Fintype.card Query * Fintype.card S) := by
  apply (stageCalls_le r I J hinc prepare restore gather distribute hp ht hg hd).trans
  calc
    _ ≤ 2 * Fintype.card Row * Fintype.card L * (1+inc) * K +
        2 * Fintype.card Query * Fintype.card Row * Fintype.card S * (1+inc) * K := by gcongr; omega
    _ = _ := by ring

/-- The explicit Hamming rectangles meet the ledger's incidence premise with
the same `labelIncidence` used in the analytic batch budget. -/
theorem hamming_incident_le (p k : ℕ) (hp : 0 < p) (side : Bool) (v : Label p (2^k)) :
    Fintype.card (Incident (hammingRectangle (hp := hp)) side v) ≤ labelIncidence p k hp := by
  cases side <;> exact le_labelIncidence p k hp _ v

/-- The four price tables for a single stage, including the selected original
labels. They can vary with the stage. -/
structure Charges (r : B → Rectangle L) (Row Query S : Type*) where
  rows : S → L
  cols : S → L
  prepare : Row × Endpoint r false → ℕ
  restore : Row × Endpoint r true → ℕ
  gather : Query × Row × RankTerm r true rows → ℕ
  distribute : Query × Row × RankTerm r false cols → ℕ

namespace Charges

noncomputable def count {r : B → Rectangle L} (x : Charges r Row Query S) : ℕ :=
  stageCalls r x.rows x.cols x.prepare x.restore x.gather x.distribute

/-- Cap on the number of recursive calls in each individual layout conversion. -/
noncomputable def Bounded {r : B → Rectangle L} (x : Charges r Row Query S) (cap : ℕ) : Prop :=
  (∀ a, x.prepare a ≤ cap) ∧ (∀ a, x.restore a ≤ cap) ∧
    (∀ a, x.gather a ≤ cap) ∧ ∀ a, x.distribute a ≤ cap

theorem count_le {r : B → Rectangle L} (x : Charges r Row Query S) {cap inc : ℕ}
    (hb : x.Bounded cap) (hi : ∀ side v, Fintype.card (Incident r side v) ≤ inc) :
    x.count ≤ 2*cap*Fintype.card Row*(1+inc)*(Fintype.card L + Fintype.card Query * Fintype.card S) :=
  stageCalls_le_factored r x.rows x.cols hi _ _ _ _ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

end Charges

open Filter

end Interchange.StageLedger

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared rectangle routing for one sum of address changes

Reserve positions are prepared once per source incidence. The query-dependent sums
stay in their rectangle coordinates except for terms incident to selected basis rows
and columns. Destination contributions from every query accumulate before the reserve
positions are restored.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageRoute

open StageLedger

variable {L B Q H E K Addr : Type} [DecidableEq L] [Fintype B] [Fintype L]
  [Fintype H] [Fintype Q] [AddCommGroup E] [Field K] [Module K E]

/-- The one copy shared by all destinations of a rectangle, in its local order. -/
noncomputable def partialTable (r : B → Rectangle L) (data : (L ⊕ (Q × Endpoint r false)) → E) :
    (L ⊕ (Q × B)) → E
  | .inl v => data (.inl v)
  | .inr (j,b) => ∑ v : (r b).sources, data (.inr (j, ⟨v.1, b, v.2⟩))

/-- Choose a singleton from its original row or use the rectangle sum previously
computed in local order. -/
noncomputable def gatherFrom (r : B → Rectangle L) (I : H → L) (j : Q) : RankTerm r true I → L ⊕ (Q × B)
  | ⟨i,none⟩ => .inl (I i)
  | ⟨_,some b⟩ => .inr (j,b.1)

/-- Sum in common order and apply the dense inverse minor there. -/
noncomputable def mixTable (r : B → Rectangle L) (I : H → L) (M : Matrix H H K)
    (data : ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r true I)) → E) :
    ((L ⊕ (Q × B)) ⊕ (Q × H)) → E
  | .inl u => data (.inl u)
  | .inr (j,i) => applyRows M (fun k =>
      data (.inr (j,⟨k,none⟩)) + ∑ b : Incident r true (I k), data (.inr (j,⟨k,some b⟩))) i

/-- Keep each direct singleton in the destination's native order. All indirect
contributions, including the negative rectangle correction, are combined locally. -/
noncomputable def scatterTable (r : B → Rectangle L) (J : H → L)
    (data : ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r false J)) → E) :
    ((L ⊕ (Q × L)) ⊕ (Q × B)) → E
  | .inl (.inl v) => data (.inl (.inl v))
  | .inl (.inr (j,w)) => ∑ i, if w = J i then data (.inr (j,⟨i,none⟩)) else 0
  | .inr (j,b) => (∑ i, if hi : J i ∈ (r b).sources then data (.inr (j, ⟨i, some ⟨b,hi⟩⟩)) else 0)
      - data (.inl (.inr (j,b)))

/-- Apply the stage's row matrices and accumulate the queries. The indirect
summand remains at the prepared destination until this table has run. -/
noncomputable def sumQueries (r : B → Rectangle L) (A₀ : E →+ E) (A : Q → E →+ E)
    (data : ((L ⊕ (Q × L)) ⊕ (Q × Endpoint r true)) → E) : L ⊕ Endpoint r true → E
  | .inl w => A₀ (data (.inl (.inl w))) + ∑ j, A j (data (.inl (.inr (j,w))))
  | .inr e => ∑ j, A j (data (.inr (j,e)))

/-- Add all the repaired contributions at each destination. -/
noncomputable def finishTable (r : B → Rectangle L) (data : (L ⊕ Endpoint r true) → E) (w : L) : E :=
  data (.inl w) + ∑ b : Incident r true w, data (.inr ⟨w,b⟩)

open StageScript

variable (r : B → Rectangle L) (I J : H → L)

/-- Prepare occupied reserves once and align each source copy with its query's
rectangle layout. The output includes one retained original per label. -/
noncomputable def partials : Program (Move r Q I J) E L (L ⊕ (Q × B)) :=
  let prepare : Program (Move r Q I J) E L (L ⊕ Endpoint r false) :=
    .route (Sum.elim id Sigma.fst) (Sum.elim (fun _ => .idle) Move.prepare)
  let align : Program (Move r Q I J) E (L ⊕ Endpoint r false) (L ⊕ (Q × Endpoint r false)) :=
    .route (Sum.map id Prod.snd) (Sum.elim (fun _ => .idle) (fun (j,e) => .align j e))
  (prepare.seq align).seq (.table (partialTable r))

/-- Only singleton and incident terms of selected rows enter the common layout. -/
noncomputable def mix (M : Matrix H H K) : Program (Move r Q I J) E (L ⊕ (Q × B))
    ((L ⊕ (Q × B)) ⊕ (Q × H)) :=
  let gather : Program (Move r Q I J) E (L ⊕ (Q × B))
        ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r true I)) :=
    .route (Sum.elim id (fun (j,t) => gatherFrom r I j t))
      (Sum.elim (fun _ => .idle) (fun (j,t) => .gather j t))
  gather.seq (.table (mixTable r I M))

/-- Only singleton and incident terms of selected columns leave the common layout. -/
noncomputable def scatter : Program (Move r Q I J) E ((L ⊕ (Q × B)) ⊕ (Q × H))
    ((L ⊕ (Q × L)) ⊕ (Q × B)) :=
  let distribute : Program (Move r Q I J) E ((L ⊕ (Q × B)) ⊕ (Q × H))
        ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r false J)) :=
    .route (Sum.map id (fun (j,t) => (j,t.1)))
      (Sum.elim (fun _ => .idle) (fun (j,t) => .distribute j t))
  distribute.seq (.table (scatterTable r J))

/-- Undo query alignment, apply the row matrices and sum the queries before undoing
the reserved-coordinate placement. -/
noncomputable def collect (A₀ : E →+ E) (A : Q → E →+ E) : Program (Move r Q I J) E
    ((L ⊕ (Q × L)) ⊕ (Q × B)) L :=
  let unalign : Program (Move r Q I J) E ((L ⊕ (Q × L)) ⊕ (Q × B))
        ((L ⊕ (Q × L)) ⊕ (Q × Endpoint r true)) :=
    .route (Sum.map id (fun (j,e) => (j,e.2.1)))
      (Sum.elim (fun _ => .idle) (fun (j,e) => .unalign j e))
  let restore : Program (Move r Q I J) E (L ⊕ Endpoint r true) (L ⊕ Endpoint r true) :=
    .route id (Sum.elim (fun _ => .idle) Move.restore)
  ((unalign.seq (.table (sumQueries r A₀ A))).seq restore).seq (.table (finishTable r))

/-- Literal grouped bank script for the sum-of-swaps stage. -/
noncomputable def stage (M : Matrix H H K) (A₀ : E →+ E) (A : Q → E →+ E) :
    Program (Move r Q I J) E L L :=
  (((partials r I J).seq (mix r I J M)).seq (scatter r I J)).seq (collect r I J A₀ A)

/-- Only the rank-sized conversions repeat for each query. Price zero means
an instruction makes no recursive interchange calls. -/
noncomputable def price (prepare : Endpoint r false → ℕ) (restore : Endpoint r true → ℕ)
    (gather : Q × RankTerm r true I → ℕ) (distribute : Q × RankTerm r false J → ℕ) :
    Move r Q I J → ℕ
  | .idle | .align .. | .unalign .. => 0
  | .prepare e => prepare e
  | .restore e => restore e
  | .gather j t => gather (j,t)
  | .distribute j t => distribute (j,t)

theorem stage_cost (M : Matrix H H K) (A₀ : E →+ E) (A : Q → E →+ E)
    (pre : Endpoint r false → ℕ) (post : Endpoint r true → ℕ)
    (gather : Q × RankTerm r true I → ℕ) (distribute : Q × RankTerm r false J → ℕ) :
    cost (price r I J pre post gather distribute) (stage r I J M A₀ A) =
      ((∑ e, pre e) + ∑ e, post e) + ((∑ t, gather t) + ∑ t, distribute t) := by
  classical
  simp [stage, partials, mix, scatter, collect, Fintype.sum_sum_type, price]
  omega

end Interchange.StageRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One family of rational address maps for the complete Hamming partition -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix

/-- The endpoints of one directed rectangle, with their original orientation. -/
noncomputable abbrev RectanglePoint {L : Type} (r : Rectangle L) :=
  {x : Bool × L // x.2 ∈ if x.1 then r.destinations else r.sources}

/-- Per-rectangle choices of dimensions, shared frame, and endpoint instructions.
The labels use the same global coordinate map in every rectangle they meet. -/
structure RectangleAtlas {L B : Type} (r : B → Rectangle L) (a : ℕ) where
  label : Bool → L → (Fin (a+2) → ℚ) ≃ₗ[ℚ] (Fin (a+2) → ℚ)
  diagonal : ∀ v x, (label true v).symm (label false v x) = x ∘ flipQuery a
  c : B → ℕ
  e : B → ℕ
  size : ∀ t, c t + e t = a
  common : (t : B) → (Fin (c t + (2 + e t)) → ℚ) ≃ₗ[ℚ] (Fin (a+2) → ℚ)
  prepare : (t : B) → RectanglePoint (r t) → (Fin a → ℚ) ≃ₗ[ℚ] (Fin (c t + e t) → ℚ)
  early : (t : B) → RectanglePoint (r t) → Matrix (Fin 2) (Fin (c t)) ℚ
  late : (t : B) → RectanglePoint (r t) → Matrix (Fin (e t)) (Fin 2) ℚ
  triangle : ∀ t i, (preparedQuery (prepare t i)).trans
    ((endpointAddress (early t i) (late t i)).trans (common t)) = label i.val.1 i.val.2

/-- The numerical Hamming rectangles admit compatible coordinate diagrams.
An empty key imposes no endpoint conditions and can use the identity frame. -/
theorem hamming_atlas (p k : ℕ) (hp : 0 < p) :
    Nonempty (RectangleAtlas (hammingRectangle (p:=p) (k:=k) (hp:=hp))
      ((2*p-1) * Fintype.card (Word p (2^k)))) := by
  classical
  let a := (2*p-1) * Fintype.card (Word p (2^k))
  let far := fun u v : Word p (2^k) => hammingDist u v = p
  have hir (u) : ¬far u u := by simp [far,Nat.ne_of_lt hp]
  let H (s : Bool) (v : Label p (2^k)) := labelAddress far p hp hir v s
  let r := hammingRectangle (p:=p) (k:=k) (hp:=hp)
  have layout (t : HammingRectangleKey p k hp) :
      ∃ c e : ℕ, c+e=a ∧
      ∃ common : (Fin (c+(2+e)) → ℚ) ≃ₗ[ℚ] (Fin (a+2) → ℚ),
      ∃ prepare : RectanglePoint (r t) → (Fin a → ℚ) ≃ₗ[ℚ] (Fin (c+e) → ℚ),
      ∃ G : RectanglePoint (r t) → Matrix (Fin 2) (Fin c) ℚ,
      ∃ D : RectanglePoint (r t) → Matrix (Fin e) (Fin 2) ℚ,
        ∀ i, (preparedQuery (prepare i)).trans ((endpointAddress (G i) (D i)).trans common) =
          H i.val.1 i.val.2 := by
    by_cases hi : Nonempty (RectanglePoint (r t))
    · let ref := Classical.choice hi
      apply rectangle_address_diagram far p hp hir _ _ ref
      apply gram_rectangle_layout far hp
      rintro ⟨⟨s,u⟩,hu⟩ ⟨⟨v,w⟩,hw⟩
      cases s <;> cases v
      · exact count_hammingRectangle_same (side := false) hu hw
      · exact count_hammingRectangle_cross hu hw
      · simpa only [far,hammingDist_comm,Bool.true_eq_false,ite_false, if_false] using
          count_hammingRectangle_cross hw hu
      · exact count_hammingRectangle_same (side := true) hu hw
    · exact ⟨a,0,rfl,LinearEquiv.refl ℚ _,fun i => (hi ⟨i⟩).elim, fun i => (hi ⟨i⟩).elim,
        fun i => (hi ⟨i⟩).elim, fun i => (hi ⟨i⟩).elim⟩
  choose c e size common prepare early late triangle using layout
  exact ⟨⟨H,fun v => labelAddress_diagonal far p hp hir v,c,e,size,common,prepare,
    early,late,triangle⟩⟩

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStagePhysical
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rectangle address layout on the entire tape

Original label addresses use the early reserve and the selected main pair. An
endpoint prepares its reserve once before the batch of queries. The rectangle
address uses a common basis for all its endpoints. The two diagram identities
hold on the entire physical address, including occupied spare coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.RectangleAtlas

open InterchangeStageLift IntegerMultiplication.Port StageLedger

variable {L B : Type} {r : B → Rectangle L} {a m : ℕ}

/-- View one catalog incidence as an oriented rectangle endpoint. -/
noncomputable def point {s : Bool} (u : Endpoint r s) : RectanglePoint (r u.2) :=
  ⟨(s,u.1),u.2.property⟩

end Interchange.RectangleAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageScriptCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recursive-call counts for the concrete shared stage

The endpoint moves occur once per occupied incidence. Only the rank-sized
gather and distribution depend on the query. All unchanged backing registers
and the query-dependent triangular endpoint maps have zero recursive price.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageRoute

open StageLedger

variable {L B H Q : Type} [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] [Fintype Q]
    {r : B → Rectangle L} {I J : H → L}

/-- Convert physical address-move prices to the four actual paid collections
per stage, retaining multiplicity for every scalar payload row. -/
noncomputable def moveCharges (Row : Type) (price : Move r Q I J → ℕ) : Charges r Row Q H where
  rows := I
  cols := J
  prepare a := price (.prepare a.2)
  restore a := price (.restore a.2)
  gather a := price (.gather a.1 a.2.2)
  distribute a := price (.distribute a.1 a.2.2)

theorem moveCharges_count (Row : Type) [Fintype Row] (price : Move r Q I J → ℕ) :
    (moveCharges Row price).count = Fintype.card Row *
      (((∑ e, price (.prepare e)) + ∑ e, price (.restore e)) +
      ((∑ t : Q × RankTerm r true I, price (.gather t.1 t.2)) +
       ∑ t : Q × RankTerm r false J, price (.distribute t.1 t.2))) := by
  change ((∑ a : Row × Endpoint r false, price (.prepare a.2)) +
      ∑ a : Row × Endpoint r true, price (.restore a.2)) +
      ((∑ a : Q × Row × RankTerm r true I, price (.gather a.1 a.2.2)) +
      ∑ a : Q × Row × RankTerm r false J, price (.distribute a.1 a.2.2)) = _
  rw [repeat_query Row (fun a : Q × RankTerm r true I => price (.gather a.1 a.2)),
    repeat_query Row (fun a : Q × RankTerm r false J => price (.distribute a.1 a.2))]
  simp [Fintype.sum_prod_type, Nat.mul_add]

omit [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] [Fintype Q] in
theorem moveCharges_bounded (Row : Type) (price : Move r Q I J → ℕ) {K : ℕ}
    (hp : ∀ e, price (.prepare e) ≤ K) (ht : ∀ e, price (.restore e) ≤ K)
    (hg : ∀ j t, price (.gather j t) ≤ K) (hd : ∀ j t, price (.distribute j t) ≤ K) :
    (moveCharges Row price).Bounded K :=
  ⟨fun a => hp a.2, fun a => ht a.2, fun a => hg a.1 a.2.2, fun a => hd a.1 a.2.2⟩

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Exact price of executing the literal stage on each of the scalar rows.
The only free-move assumptions concern the identity and the two triangular
endpoint maps; the other four prices are the supplied layout prices. -/
theorem scalar_stage_cost (Row : Type) [Fintype Row] (M : Matrix H H K)
    (A₀ : E →+ E) (A : Q → E →+ E) (quote : Move r Q I J → ℕ)
    (hi : quote .idle = 0) (ha : ∀ j e, quote (.align j e) = 0)
    (hu : ∀ j e, quote (.unalign j e) = 0) :
    Fintype.card Row * StageScript.cost quote (stage r I J M A₀ A) = (moveCharges Row quote).count := by
  let pre e := quote (.prepare e)
  let post e := quote (.restore e)
  let g (t : Q × RankTerm r true I) := quote (.gather t.1 t.2)
  let d (t : Q × RankTerm r false J) := quote (.distribute t.1 t.2)
  have heq : quote = price r I J pre post g d := by
    funext x
    cases x <;> first | rfl | exact hi | apply ha | apply hu
  calc
    _ = Fintype.card Row * StageScript.cost (price r I J pre post g d) (stage r I J M A₀ A) :=
      congrArg (fun f => Fintype.card Row * StageScript.cost f (stage r I J M A₀ A)) heq
    _ = _ := by rw [stage_cost, moveCharges_count]

/-- The actual bank script fits the stage estimate used in the recursion. -/
theorem scalar_stage_cost_le (Row : Type) [Fintype Row] (M : Matrix H H K)
    (A₀ : E →+ E) (A : Q → E →+ E) (quote : Move r Q I J → ℕ)
    (hi : quote .idle = 0) (ha : ∀ j e, quote (.align j e) = 0)
    (hu : ∀ j e, quote (.unalign j e) = 0) {cap inc : ℕ}
    (hp : ∀ e, quote (.prepare e) ≤ cap) (ht : ∀ e, quote (.restore e) ≤ cap)
    (hg : ∀ j t, quote (.gather j t) ≤ cap) (hd : ∀ j t, quote (.distribute j t) ≤ cap)
    (hinc : ∀ side v, Fintype.card (Incident r side v) ≤ inc) :
    Fintype.card Row * StageScript.cost quote (stage r I J M A₀ A) ≤
      2*cap*Fintype.card Row*(1+inc)*(Fintype.card L+Fintype.card Q*Fintype.card H) := by
  rw [scalar_stage_cost Row M A₀ A quote hi ha hu]
  exact (moveCharges Row quote).count_le (moveCharges_bounded Row quote hp ht hg hd) hinc

open Filter

end Interchange.StageRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupportCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One instruction radix for dense and triangular physical supports

The legal program stored for each change acts at every field width. Its
permutation on the entire pair of address tapes specializes the full rational
change. In particular rational identities among different support choices
remain valid after choosing the radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Support

open IntegerMultiplication.Port Matrix NearSquareRoot.InterchangeStageLift

variable {J : Type} [DecidableEq J] [Fintype J] {rank : J → ℕ}

theorem address_isUnit {d : ℕ} (F : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) :
    IsUnit (addressMatrix F) :=
  ⟨⟨addressMatrix F, addressMatrix F.symm, addressMatrix_inv_mul F.symm, addressMatrix_inv_mul F⟩,rfl⟩

end Interchange.Support

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePackedPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shared bank program for a packed binary pencil

Each extension coefficient acts by its multiplication matrix on independent
ground-field rows. The address size and the spectator values can vary while the
clock, coefficient tables, rectangle minor and finite bank script remain fixed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.PackedPencil

open StageScript OAI.LinearAlgebra.FiniteFourier Matrix SwapSpectrum
open SwapRepair hiding stage

variable {K C Addr L B H : Type} [Field K] {m : ℕ}

/-- Apply one block matrix to packed ground-field components pointwise. -/
noncomputable def mixer
    (A : Pattern m → ClockPos m → ClockPos m → Coeff K m) :
    (Index m → K) →+ (Index m → K) where
  toFun x i :=
    let t := (rowIndex m).symm i.1
    ∑ v, (coefficientMatrix (A t.1 t.2 v) *ᵥ fun d => x (rowIndex m (t.1,v),d)) i.2
  map_zero' := by ext; simp [Matrix.mulVec, dotProduct]
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (Matrix.mulVec_add ..) _

variable [Fintype L] [DecidableEq L] [Fintype B] [Fintype H]
  (r : B → Rectangle L) (I J : H → L)
  (M : Matrix H H K)
  (e : Environment K m)

noncomputable def program : Program (StageRoute.Move r (Fin m) I J) (Index m → K) L L :=
  StageRoute.stage r I J M (mixer e.pencil.A₀) (fun j => mixer (fun β => e.pencil.A β j 1))

end Interchange.PackedPencil

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralComponents
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral sweeps on ground-alphabet rows

The inverse of two in the repair extension is the image of the inverse of two
in the ground ring. Consequently every coordinate of an extension check row
has its own ordinary ground-ring sweep, including both ends of fixed orbits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralComponents

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom InterchangeAddress SwapRepair

variable {K J : Type} [CommRing K] [Nontrivial K] [DecidableEq J] {m : ℕ}

omit [Nontrivial K] in
theorem invRadix_eq (e : Environment K m) (half : K) (hh : 2 * half = 1) :
    e.invRadix = algebraMap K (Coeff K m) half := by
  have h₁ : (2 : Coeff K m) * algebraMap K (Coeff K m) half = 1 := by
    rw [two_mul] at hh ⊢
    simpa only [map_add, map_one] using congrArg (algebraMap K (Coeff K m)) hh
  have h₂ : e.invRadix * (2 : Coeff K m) = 1 := by simpa using e.invRadix_mul
  calc
    e.invRadix = e.invRadix * (2 * algebraMap K (Coeff K m) half) := by rw [h₁, mul_one]
    _ = _ := by rw [← mul_assoc, h₂, one_mul]

end InterchangeSpectralComponents

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting constants for the batched interchange

The support matrix, incident rectangles, rational address coordinates and
binary spectral-repair rows are all those of the implemented constructions.
Both the bound on the main calls and the reserve contraction use the same
dyadic alphabet. A coefficient of the repair extension carries a full batch
of independent ground-field components.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Filter OAI.LinearAlgebra.FiniteFourier

/-- Number of width-`f` recursive calls in the batched stage estimate with
`c` calls per address dimension in one local layout conversion. This integer
counts the unnormalized total over the independent rows and labels. -/
noncomputable def batchCalls (p k m c : ℕ) [Fact p.Prime] : ℕ :=
  let q := 2^k
  let D := Fintype.card (GramIndex (2*p-1) (Word p q))
  let N := Fintype.card (Label p q)
  let r := (hammingLabelMatrix p q).rank
  let inc := labelIncidence p k (Fact.out : p.Prime).pos
  (4*SwapRepair.order m)*(c*independentRows m*D*(1+inc)*(N+m*r)) +
    4*m*correctedRows m*N

/-- A characteristic and a dyadic label alphabet for which the main batch
cost and the occupied reserve fields simultaneously satisfy the recursion
inequalities. The characteristic depends only on the exponent, and the choice
of `k` works for every input at the chosen `m`. -/
theorem exists_contracted_batch {α γ : ℝ} (hγ : 1/2 < γ) (ha : γ < α) (c : ℕ) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∀ᶠ m : ℕ in atTop, ∃ k : ℕ,
      let q := 2^k
      let reserve := (2*p-1) * q^(2*p-1)
      ((@batchCalls p k m c hp : ℕ) : ℝ) ≤ (independentRows m : ℝ) *
        Fintype.card (Label p q) * (m : ℝ)^γ ∧
      2*(m:ℝ)^γ + 2*reserve < (m:ℝ)^α := by
  obtain ⟨p, hp, hodd, hg⟩ := exists_interchange_characteristic hγ
  have : Fact p.Prime := ⟨hp⟩
  let B : ℝ := max 80 c
  refine ⟨p, inferInstance, hodd, ?_⟩
  filter_upwards [eventually_hamming_batch_budget p γ B hg, reserve_contraction hp.pos ha hg,
    eventually_ge_atTop (2:ℕ)] with m hmain hspace hm
  obtain ⟨k, _, hupp, hb⟩ := hmain
  refine ⟨k, ?_, hspace k (by simpa using hupp)⟩
  have hst : ((4*SwapRepair.order m : ℕ) : ℝ) ≤ B*Real.sqrt (m*(1+Real.log m)) :=
    (order_time m hm).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  have he := hb (4*SwapRepair.order m) (independentRows m) (correctedRows m)
    (independentRows_pos m) hst (correctedRows_le m)
  dsimp only [batchCalls]
  push_cast at he ⊢
  refine le_trans ?_ he
  gcongr
  exact le_max_right ..

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeContractedFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single physical atlas and radix satisfying the recursion contraction

The last group of radix digits can be incomplete. Choosing the common
specialization prime larger than the number of independent label rows makes
its padding affordable in the same inequality as the occupied reserve.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Filter OAI.LinearAlgebra.FiniteFourier IntegerMultiplication.Port

theorem packed_price_lt {b W m ncall : ℕ} {γ : ℝ} (hW : 0 < W) (hb : W < b) (hm : 0 < m)
    (hn : (ncall : ℝ) ≤ (W : ℝ)*(m : ℝ)^γ) :
    ((ncall * BatchRows.groups b W : ℕ) : ℝ) / b < 2*(m : ℝ)^γ := by
  have hvol := BatchRows.groups_volume_lt (b:=b) hW
  have hvol' : (W : ℝ) * BatchRows.groups b W < 2*(b : ℝ) := by
    exact_mod_cast (show W * BatchRows.groups b W < 2*b by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' : (0 : ℝ) < b := by exact_mod_cast hW.trans hb
  apply (div_lt_iff₀ hb').mpr
  push_cast
  calc
    _ ≤ ((W : ℝ)*(m : ℝ)^γ)*BatchRows.groups b W :=
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
    _ = ((W : ℝ)*BatchRows.groups b W)*(m : ℝ)^γ := by ring
    _ < (2*(b : ℝ))*(m : ℝ)^γ := mul_lt_mul_of_pos_right hvol' (Real.rpow_pos_of_pos hm' _)
    _ = _ := by ring

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementarySchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compact pass schedule for elementary column XOR

Each pass uses one pair of corresponding address bits in two fixed slots.
The three binary fields in an agenda entry describe the prefix, the gap
between those bits, and the suffix. Only the current entry is expanded
to unary cut rulers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySchedule

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh

variable {A : ℕ}

/-- The bit positions inside a slot are enumerated least significant first. -/
noncomputable def slotWidth (A : ℕ) (s : Shape) := grow A (s.level-1)

end PhysicalWalshNode.ElementarySchedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseField
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two active bits between arbitrary spectator fields

The physical ordinal is `(prefix*4 + digit)*suffixCount + suffix`. Split
its four digit classes, mix the four aligned streams using the exact ±1/2
table, and merge them into the original order. Both spectator rulers and
the precision ruler are preserved for the surrounding driver.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open IntegerMultiplication Code PhysicalWalsh

noncomputable abbrev Field (P B w : ℕ) := Fin P → Fin 4 → Fin B → Dusk.Grain w

/-- Original flat physical order on all `P*4*B` records. -/
noncomputable def flat {P B w : ℕ} (x : Field P B w) : List Dusk.Pair :=
  List.ofFn (fun t : Fin (P*4*B) => Dusk.mark (x t.divNat.divNat t.divNat.modNat t.modNat))

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeFuel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform arena bounds for the descriptor-carrying recursive template

On a positive level, a work lane holds at most the parent record count and its
active width equals the parent's selected width. At level zero the uniform
layout still names `2*A` bits; the resulting factor depends only on the fixed
arity. The bound therefore also covers the unused base-level template header.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh

/-- The outer fixed-point width supplies a common capacity for every child. -/
noncomputable def withinWidth (A : ℕ) (s : Shape) : Prop := count A s ≤ 2^(s.w+1)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeEnvelope
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accounting for local scans and the compact header of a Walsh node

The record and descriptor costs are charged here. An address router can
supply its separate scan and workspace bounds on the same node geometry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open PhysicalWalsh

/-- Number of record bits in the occupied parent bank. -/
noncomputable def bitVolume (A : ℕ) (s : Shape) : ℝ := (count A s : ℝ)*(s.w+1)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFactors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering signs and partial transforms of a single binary column

These constructors produce programs for arbitrary sign tables, partial Walsh
transforms in any binary basis, and their compositions. Signs and changes of
basis use zero child calls. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset SynchronizedPadding SynchronizedPair KernelNormalization

variable {A : ℕ}

noncomputable def childLocal (a : Fin A) : Local A := fun y x =>
  if ∀ b ≠ a, x b = y b then walsh (y a) (x a) else 0

theorem child_entry (a : Fin A) (y x : Column A) :
    (childEntry a y x : ℂ) = ∏ t, childLocal a (letterAt y t) (letterAt x t) := by
  rw [Fin.prod_univ_two]
  let P (t : Fin 2) := ∀ b ≠ a, letterAt x t b = letterAt y t b
  have iff : (∀ b ≠ a, x b = y b) ↔ P 0 ∧ P 1 := by
    constructor
    · intro hs
      exact ⟨fun b h => congrFun (hs b h) 0, fun b h => congrFun (hs b h) 1⟩
    · intro ⟨h₀,h₁⟩ b hb
      funext t
      fin_cases t
      · exact h₀ b hb
      · exact h₁ b hb
  change (childEntry a y x : ℂ) =
    (if P 0 then walsh _ _ else 0) * (if P 1 then walsh _ _ else 0)
  unfold childEntry
  simp only [iff]
  by_cases h₀ : P 0 <;> by_cases h₁ : P 1 <;> simp [h₀,h₁]
  rw [pairEntry_complex]
  simp [axis, Fin.prod_univ_two, letterAt]

theorem implements_child (a : Fin A) : Implements (Plan.child a) (childLocal a) := by
  intro h
  ext y x
  change (algebraMap ℚ ℂ) (∏ c, childEntry a (y c) (x c)) =
    ∏ t : Fin h × Fin 2, childLocal a ((expose h) y t) ((expose h) x t)
  rw [map_prod, Fintype.prod_prod_type]
  exact prod_congr rfl (fun c _ => child_entry a (y c) (x c))

noncomputable def partialLocal (s : List (Fin A)) : Local A := (s.map childLocal).prod

/-- One column transform with a prescribed child-call budget. -/
noncomputable def Realizes (budget : ℕ) (M : Local A) : Prop :=
  ∃ p : Plan A 1 1, p.calls ≤ budget ∧ Implements p M

theorem Realizes.mul {s t : ℕ} {M N : Local A} (hM : Realizes s M)
    (hN : Realizes t N) : Realizes (s+t) (M*N) := by
  obtain ⟨p,hp,ep⟩ := hM
  obtain ⟨q,hq,eq⟩ := hN
  exact ⟨p.seq q, Nat.add_le_add hp hq, ep.seq eq⟩

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassPartial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial normalized Walsh transforms in fixed linear coordinates

Both end charts may choose any binary bases of the full address. The active
coordinate block costs one child per axis. The residual block is copied through
the transform. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset SynchronizedPadding SynchronizedPair KernelNormalization
open scoped BigOperators

noncomputable section

variable {A k : ℕ}

/-- The normalized two-point Walsh matrix on binary digits. -/
noncomputable abbrev bitWalsh : Matrix (ZMod 2) (ZMod 2) ℂ := walsh

noncomputable def singleStage (a b : Fin A) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if b = a then bitWalsh else 1

theorem tensor_singleStage (a : Fin A) :
    tensorMatrix (singleStage a) = childLocal a := by
  ext y x
  change (∏ b, singleStage a b (y b) (x b)) = _
  unfold childLocal
  split_ifs with h
  · rw [prod_eq_single a]
    · simp [singleStage]
    · intro b _ hb
      simp [singleStage, hb, Matrix.one_apply, h b hb]
    · simp
  · push Not at h
    obtain ⟨b,hb,hn⟩ := h
    exact prod_eq_zero (mem_univ b) (by simp [singleStage, hb, hn.symm])

/-- Single-column matrix of the program on any list of distinct axes. -/
theorem partial_tensor (axes : List (Fin A)) (h : axes.Nodup) :
    partialLocal axes = tensorMatrix (fun b => if b ∈ axes then bitWalsh else 1) := by
  induction axes with
  | nil => simp [partialLocal]
  | cons a axes ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    change childLocal a * partialLocal axes = _
    rw [← tensor_singleStage, ih ht, ← tensorMatrix_mul]
    congr 1
    funext b
    by_cases eq : b = a
    · subst b; simp [singleStage,ha]
    · simp [singleStage,eq]

/-- Split an address into a prefix and the remaining coordinates. -/
noncomputable def splitBits (k r : ℕ) : Bits (k + r) ≃ₗ[ZMod 2] Bits k × Bits r where
  toFun x := (fun i => x (Fin.castAdd r i), fun j => x (Fin.natAdd k j))
  invFun x := Fin.append x.1 x.2
  left_inv x := by ext i; exact Fin.addCases (by simp) (by simp) i
  right_inv x := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- Normalized Walsh on the first block and equality on the residual block.
Input and output charts may differ. -/
noncomputable def partialChart (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × R) : Local A := by
  classical
  exact fun y x => if (ey y).2 = (ex x).2 then
    (w : ℂ)^k * character ((ey y).1 ⬝ᵥ (ex x).1) else 0

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCharged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binary common kernel on a charged rectangle

A fixed reference chart puts the two active halves and the spectators into
common coordinates. Each incidence changes to or from that chart freely.
In the common chart two quadratic signs enclose a partial Walsh transform
on exactly twice the common dimension.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Charged

open OAI.LinearAlgebra.FiniteFourier Matrix Finset KernelNormalization SynchronizedPair
noncomputable section

noncomputable abbrev Common (V T : Type*) := PrimeCommonAddress (Fin 1) V T
variable {V T : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup T] [Module F T] {A D : ℕ}

noncomputable def paired (p q : V ≃ₗ[F] Bits D) :
    ((Fin 1 → V) × (Fin 1 → V)) ≃ₗ[F] Bits (D+D) :=
  (((LinearEquiv.funUnique (Fin 1) F V).trans p).prodCongr
    ((LinearEquiv.funUnique (Fin 1) F V).trans q)).trans (splitBits D D).symm

noncomputable def inputChart (p q : V ≃ₗ[F] Bits D) : Common V T ≃ₗ[F] Bits (D+D) × T :=
  (paired p q).prodCongr (LinearEquiv.refl F T)

noncomputable def outputChart (p q : V ≃ₗ[F] Bits D) : Common V T ≃ₗ[F] Bits (D+D) × T :=
  ((LinearEquiv.prodComm F _ _).trans (paired q p)).prodCongr (LinearEquiv.refl F T)

theorem dot_charts (p q : V ≃ₗ[F] Bits D) (o i : Common V T) :
    ((outputChart p q) o).1 ⬝ᵥ ((inputChart p q) i).1 =
      (p (i.1.1 0) ⬝ᵥ q (o.1.2 0)) + (p (o.1.1 0) ⬝ᵥ q (i.1.2 0)) := by
  change Fin.append (q (o.1.2 0)) (p (o.1.1 0)) ⬝ᵥ
    Fin.append (p (i.1.1 0)) (q (i.1.2 0)) = _
  rw [dotProduct, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The quadratic phase at either endpoint of the transform. -/
noncomputable def chirp (B : LinearMap.BilinForm F V) (x : Common V T) : F :=
  -(B (x.1.1 0) (x.1.2 0))

/-- Move source label coordinates into the reference chart. -/
noncomputable def source (ref ex : Bits A ≃ₗ[F] Common V T) : Local A :=
  pushAddress (ex.trans ref.symm)

/-- Move the reference chart back to destination label coordinates. -/
noncomputable def target (ref ey : Bits A ≃ₗ[F] Common V T) : Local A :=
  pushAddress (ref.trans ey.symm)

end
end KernelPass.Charged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassChargedFrame
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary coordinates for the paired label frames

The distinguished component occupies coordinate zero, followed by the auxiliary
coordinates. In these coordinates each label's two frames carry the routing
form to the ordinary dot product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace KernelPass

open OAI.LinearAlgebra.FiniteFourier

/-- Attach the distinguished bit to the front of the auxiliary word. -/
noncomputable def prependCoord : (D : ℕ) → 0 < D → (ZMod 2 × Bits (D-1)) ≃ₗ[ZMod 2] Bits D
  | 0, h => (Nat.not_lt_zero _ h).elim
  | n+1, _ => Fin.consLinearEquiv (ZMod 2) (fun _ : Fin (n+1) => ZMod 2)

theorem prependCoord_pair (D : ℕ) (h : 0 < D) (x y : ZMod 2 × Bits (D-1)) :
    dotProduct (prependCoord D h x) (prependCoord D h y) =
      x.1 * y.1 + ∑ i, x.2 i * y.2 i := by
  cases D with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n =>
    rw [dotProduct, Fin.sum_univ_succ]
    rfl

@[simp] theorem prependCoord_zeroCoord (D : ℕ) (h : 0 < D) (x : ZMod 2 × Bits (D-1)) :
    prependCoord D h x ⟨0,h⟩ = x.1 := by
  cases D with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n => rfl

variable {L b : ℕ} (G : BitRoutingGeometry 2 L b) (v : BitLabel L b)

/-- The paired coordinate maps of a label, with the distinguished slot and
auxiliary word concatenated into a single fixed-width binary address. -/
noncomputable def labelFrame (second : Bool) : G.Space ≃ₗ[ZMod 2] Bits G.D :=
  (G.halfChart v second).trans (prependCoord G.D G.dim_pos)

theorem labelFrame_pair (x y : G.Space) :
    G.form x y = dotProduct (labelFrame G v false x) (labelFrame G v true y) := by
  rw [labelFrame, labelFrame, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    prependCoord_pair]
  exact (G.labelCharts v).pair x y

end KernelPass

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Indexed banks of independent singleton plans

Fixed finite row sets can be numbered before the address width is selected.
The entry blocks of the resulting plan multiply over the intermediate row set.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset
open scoped BigOperators

variable {A h : ℕ} {I J O K : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype K]

noncomputable abbrev Mat (A h : ℕ) := Matrix (Addr A h) (Addr A h) ℚ
noncomputable abbrev On (A : ℕ) (I O : Type) [Fintype I] [Fintype O] := Plan A (Fintype.card I) (Fintype.card O)

noncomputable def block (p : On A I O) (h : ℕ) : Matrix O I (Mat A h) :=
  fun b a y x => p.eval h (Fintype.equivFin O b,y) (Fintype.equivFin I a,x)

theorem block_seq (p : On A J O) (q : On A I J) (h : ℕ) :
    block (I := I) (O := O) (p.seq q) h = block (I := J) (O := O) p h * block (I := I) (O := J) q h := by
  ext b a y x
  simp only [block, Plan.eval, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact (Fintype.equivFin J).sum_comp _ |>.symm

/-- Numbered diagonal of a (possibly empty) family of distinct singleton plans. -/
noncomputable def rows : (n : ℕ) → (Fin n → Plan A 1 1) → Plan A n n
  | 0, _ => .mix Fin.elim0
  | n+1, p => (rows n fun j => p j.castSucc).parallel (p (Fin.last n))

theorem calls_rows (n : ℕ) (p : Fin n → Plan A 1 1) :
    (rows n p).calls = ∑ j, (p j).calls := by
  induction n with
  | zero => simp [rows, Plan.calls]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + (p (Fin.last n)).calls) (ih _)

theorem eval_rows (n : ℕ) (p : Fin n → Plan A 1 1) (h : ℕ) (b a : Fin n) (y x : Addr A h) :
    (rows n p).eval h (b,y) (a,x) = if b = a then oneRow ((p b).eval h) y x else 0 := by
  induction n with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    refine Fin.addCases (m := n) (n := 1) (fun i => ?_) (fun i => ?_) b <;>
      refine Fin.addCases (m := n) (n := 1) (fun j => ?_) (fun j => ?_) a
    · simp only [rows, Plan.eval, directSum, Fin.addCases_left, Fin.castAdd_inj]
      rw [show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl]
      exact ih _ _ _
    · have hn : Fin.castAdd 1 i ≠ Fin.natAdd n j := fun he => by
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [rows, Plan.eval, directSum, hn]
    · have hn : Fin.natAdd n i ≠ Fin.castAdd 1 j := fun he => by
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [rows, Plan.eval, directSum, hn]
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      simp only [rows, Plan.eval, directSum, Fin.addCases_right, ite_true, if_true, oneRow]
      rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext (by simp)]

noncomputable def diagonal (p : I → Plan A 1 1) : On A I I :=
  rows (Fintype.card I) (p ∘ (Fintype.equivFin I).symm)

theorem calls_diagonal (p : I → Plan A 1 1) :
    (diagonal p).calls = ∑ j, (p j).calls := by
  rw [diagonal, calls_rows]
  exact (Fintype.equivFin I).symm.sum_comp (fun i => (p i).calls)

theorem block_diagonal [DecidableEq I] (p : I → Plan A 1 1) (h : ℕ) :
    block (I := I) (O := I) (diagonal p) h = Matrix.diagonal (fun j => oneRow ((p j).eval h)) := by
  ext b a y x
  unfold block diagonal
  rw [eval_rows]
  by_cases e : b = a <;> simp [Matrix.diagonal, e]

noncomputable def mixing (c : O → I → Coefficient) : On A I O :=
  .mix fun b a => c ((Fintype.equivFin O).symm b) ((Fintype.equivFin I).symm a)

theorem block_mixing (c : O → I → Coefficient) (h : ℕ) :
    block (I := I) (O := O) (mixing c) h = Matrix.of fun b a => (value (c b a)) • (1 : Mat A h) := by
  classical
  ext b a y x
  simp [block, mixing, Plan.eval, Matrix.one_apply, eq_comm]

/-- Realize a rectangular array of arbitrary singleton plans. The input rows are
copied to the array, processed independently, and summed by output row. -/
noncomputable def entries (p : O → I → Plan A 1 1) : On A I O := by
  classical
  exact (mixing (A := A) (fun b (k : O × I) => if k.1 = b then (1,0) else (0,0))).seq
    ((diagonal (fun k : O × I => p k.1 k.2)).seq
      (mixing (fun (k : O × I) a => if k.2 = a then (1,0) else (0,0))))

theorem calls_entries (p : O → I → Plan A 1 1) :
    (entries p).calls = ∑ b, ∑ a, (p b a).calls := by
  classical
  simp [entries, Plan.calls, mixing, calls_diagonal, Fintype.sum_prod_type]

theorem block_entries (p : O → I → Plan A 1 1) (h : ℕ) :
    block (I := I) (O := O) (entries p) h = Matrix.of fun b a => oneRow ((p b a).eval h) := by
  classical
  unfold entries
  rw [block_seq (J := O × I), block_seq (J := O × I), block_mixing, block_diagonal,
    block_mixing]
  funext b a
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.of_apply, Fintype.sum_prod_type]
  have pick (b : Prop) [Decidable b] : value (if b then (1,0) else (0,0)) = if b then 1 else 0 := by
    split <;> simp [value]
  simp [pick, ite_smul, ite_mul, mul_ite]

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single restricted pencil from a signed rectangle decomposition

The label identity cancels every cross-label block. Source and destination
endpoint costs are charged only at the incident labels. A charged rectangle
uses one common bank per query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset
open scoped BigOperators

variable {A : ℕ} {L W J F C : Type} [Fintype L] [Fintype W] [Fintype J] [Fintype F] [Fintype C]
variable [DecidableEq L] [DecidableEq W]

noncomputable abbrev Kernels (A : ℕ) (J L : Type) := (h : ℕ) → J → L → L → Mat A h

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEndpointCross
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additive frequency and label coordinates of a free rectangle

The residual permutations supplied by the two cross pairings preserve
addition. This makes their intervening bridge a binary linear reindexing,
with a single output sign. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEndpointCross
noncomputable section

open OAI.LinearAlgebra.FiniteFourier Module Matrix

noncomputable def endpointLabelAddChart {ℓ : ℕ} [Fact ℓ.Prime] {C J U E : Type*}
    [AddCommGroup E] [Module (ZMod ℓ) E] [FiniteDimensional (ZMod ℓ) E]
    {v w : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
    (X : AuxiliarySlice v H) (Y : AuxiliarySlice w H) :
    (EndpointDigitPairs C (Fin (finrank (ZMod ℓ) H)) (ZMod ℓ) ×
        EndpointLabelResidualIndex C J (ZMod ℓ) X.C Y.C) ≃+
      ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) where
  toEquiv := endpointLabelFinChart X Y
  map_add' x y := by
    let b := (finBasis (ZMod ℓ) H).equivFun
    let d := endpointAuxPairedAddChart (C := C) X.split.toAddEquiv Y.split.toAddEquiv
    let e := endpointAuxAddChart (J := J) d
    let g : EndpointDigitPairs C (Fin (finrank (ZMod ℓ) H)) (ZMod ℓ) → (C → H) × (C → H) :=
      fun v => ((fun c => b.symm (v.1 c)), fun c => b.symm (v.2 c))
    have hg : g (x.1 + y.1) = g x.1 + g y.1 := by
      apply Prod.ext <;> funext c <;> apply map_add
    change endpointCurryRows.symm (e (g (x.1 + y.1), x.2 + y.2)) = _
    rw [hg, show (g x.1 + g y.1, x.2+y.2) = (g x.1,x.2)+(g y.1,y.2) by rfl, map_add]
    rfl

noncomputable def crossResidual {C J L R₁ R₂ V : Type*}
    [AddCommGroup L] [AddCommGroup R₁] [AddCommGroup R₂] [AddCommGroup V]
    (j : J) (a : L × R₁ ≃+ V) (b : L × R₂ ≃+ V) :
    EndpointLabelResidualIndex C J L R₁ R₂ ≃+
      ((C → V) × (C → V)) × ((C × {k : J // k ≠ j} → L) × (C × {k : J // k ≠ j} → L)) where
  toEquiv := (endpointLabelResidual j).trans
    ((((Equiv.piCongrRight (fun _ : C => a.toEquiv)).prodCongr
      (Equiv.piCongrRight (fun _ : C => b.toEquiv))).trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _))
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext c
      exact map_add b (x.1.2 c j,x.2.2 c) (y.1.2 c j,y.2.2 c)
    · funext c
      exact map_add a (x.1.1 c j,x.2.1 c) (y.1.1 c j,y.2.1 c)

variable {ℓ f : ℕ} [Fact ℓ.Prime] {E U J : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]
  [FiniteDimensional (ZMod ℓ) E]
  {v₁ v₂ w₁ w₂ : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)}

/-- The source and destination residual addresses bijectively encode opposite
endpoint frequencies and a common spectator. The complete cross pairing is
the sum of the two endpoint Fourier phases and a phase on representatives. -/
theorem exists_endpointLabelCross_add
    (B : LinearMap.BilinForm (ZMod ℓ) E) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (H : Submodule (ZMod ℓ) E) (X₁ : AuxiliarySlice v₁ H) (X₂ : AuxiliarySlice v₂ H)
    (Z₁ : AuxiliarySlice w₁ (H.orthogonalBilin B)) (Z₂ : AuxiliarySlice w₂ (H.orthogonalBilin B))
    (j : J) :
    ∃ (s : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) X₁.C X₂.C ≃+
        PrimeCommonPair ℓ f (finrank (ZMod ℓ) (H.orthogonalBilin B)) × PrimeCommonSpectators (Fin f) j ℓ)
      (t : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C ≃+
        PrimeCommonPair ℓ f (finrank (ZMod ℓ) H) × PrimeCommonSpectators (Fin f) j ℓ)
      (r : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) X₁.C X₂.C →
        EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C → ZMod ℓ),
      (∀ v, (s v).2 = (endpointLabelResidual j v).2) ∧
      (∀ v, (t v).2 = (endpointLabelResidual j v).2) ∧ ∀ i o,
      endpointCrossPair B
        (primeCommonQueryChart j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂)
          (endpointLabelFinChart X₁ X₂ i)).1
        (primeCommonQueryChart j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂)
          (endpointLabelFinChart Z₁ Z₂ o)).1 =
        (∑ c, ∑ k, (i.1.1 c k * (t o.2).1.1 c k + i.1.2 c k * (t o.2).1.2 c k)) +
        (∑ c, ∑ k, ((s i.2).1.1 c k * o.1.1 c k + (s i.2).1.2 c k * o.1.2 c k)) +
        r i.2 o.2 := by
  obtain ⟨bS₁,bT₂,h₁₂⟩ := exists_endpointSliceCrossCoordinates B hB hs H X₁ Z₂
  obtain ⟨bS₂,bT₁,h₂₁⟩ := exists_endpointSliceCrossCoordinates B hB hs H X₂ Z₁
  let residual (s : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) X₁.C X₂.C)
      (t : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C) :=
    ∑ c : Fin f,
      (B (X₁.chart (0,(endpointLabelResidual j s).1.1 c)) (Z₂.chart (0,(endpointLabelResidual j t).1.2 c)) +
       B (X₂.chart (0,(endpointLabelResidual j s).1.2 c)) (Z₁.chart (0,(endpointLabelResidual j t).1.1 c)))
  refine ⟨crossResidual j bS₁.toAddEquiv bS₂.toAddEquiv,
    crossResidual j bT₁.toAddEquiv bT₂.toAddEquiv, residual, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨h,s⟩ ⟨p,t⟩
  let u := (endpointLabelResidual j s).1
  let v := (endpointLabelResidual j t).1
  let bH := (finBasis (ZMod ℓ) H).equivFun
  let bP := (finBasis (ZMod ℓ) (H.orthogonalBilin B)).equivFun
  change (∑ c, (B (X₁.chart (bH.symm (h.1 c), u.1 c)) (Z₂.chart (bP.symm (p.2 c), v.2 c)) +
      B (Z₁.chart (bP.symm (p.1 c), v.1 c)) (X₂.chart (bH.symm (h.2 c), u.2 c)))) =
    (∑ c, ∑ k, (h.1 c k * bT₂ (v.2 c) k + h.2 c k * bT₁ (v.1 c) k)) +
    (∑ c, ∑ k, (bS₂ (u.2 c) k * p.1 c k + bS₁ (u.1 c) k * p.2 c k)) +
    (∑ c, (B (X₁.chart (0,u.1 c)) (Z₂.chart (0,v.2 c)) + B (X₂.chart (0,u.2 c)) (Z₁.chart (0,v.1 c))))
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [hs.eq (Z₁.chart _) (X₂.chart _), h₁₂, h₂₁]
  simp only [bH, bP, LinearEquiv.apply_symm_apply, Finset.sum_add_distrib, dotProduct]
  abel

end
end KernelEndpointCross

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassEndpointPair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.prependCoord_zeroCoord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalized Fourier endpoint on the two active halves of a label -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset OAI.LinearAlgebra.FiniteFourier KernelNormalization SynchronizedPair
noncomputable section

noncomputable def collapsePair (h : ℕ) :
    PrimeCommonPair 2 1 h ≃ₗ[ZMod 2] Bits h × Bits h where
  toFun x := (x.1 0,x.2 0)
  invFun z := (fun _ => z.1, fun _ => z.2)
  left_inv x := by ext c i <;> rw [Subsingleton.elim c 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pairBits (h : ℕ) :
    PrimeCommonPair 2 1 h ≃ₗ[ZMod 2] Bits (h+h) :=
  (collapsePair h).trans (splitBits h h).symm

theorem pair_dot {h : ℕ} (y x : PrimeCommonPair 2 1 h) :
    pairBits h y ⬝ᵥ pairBits h x =
      ∑ c, ∑ i, (x.1 c i * y.1 c i + x.2 c i * y.2 c i) := by
  change (∑ b, Fin.append (y.1 0) (y.2 0) b * Fin.append (x.1 0) (x.2 0) b) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  simp [Finset.sum_add_distrib,mul_comm]

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassEndpoints
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical source and target passes of a binary geometric rectangle

In one column the two halves of the shared subspace give a partial Walsh
transform. The auxiliary character is evaluated at the input of the source
pass and at the output of the target pass. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

noncomputable section
open OAI.LinearAlgebra.FiniteFourier KernelNormalization Matrix Module

variable {A : ℕ} {J U : Type} [Fintype J] [Fintype U]
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {p q : E ≃ₗ[ZMod 2] ZMod 2 × (U → ZMod 2)} {H : Submodule (ZMod 2) E}
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C]

noncomputable abbrev Residual := EndpointLabelResidualIndex (Fin 1) J (ZMod 2) P.C Q.C

noncomputable def readChart
    (e : Bits A ≃ₗ[ZMod 2] PrimeSpectrumDigits (Fin 1 × (J ⊕ U)) 2) :
    Bits A ≃ₗ[ZMod 2] PrimeCommonPair 2 1 (finrank (ZMod 2) H) × Residual (J := J) P Q :=
  e.trans (KernelEndpointCross.linear
    (KernelEndpointCross.endpointLabelAddChart (C := Fin 1) (J := J) P Q)).symm

end

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilDescent
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.checkEquiv_left _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.checkEquiv_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of binary pencil coefficients to dyadic rows

Multiplication by a fixed element of the repair algebra uses its signed
circulant coefficient matrix. Replacing each entry of a matrix by this block
acts on all basis components of every input and output row. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilDescent

open CyclotomicCode
open scoped CyclotomicCode Matrix

variable {a : ℕ} {I J K : Type*}

theorem scalarBlock_mulVec (r x : Number a) (k : Coord a) :
    ((scalarBlock r : Matrix _ _ _) *ᵥ x.coeffs) k = (r * x).coeffs k := by
  change ∑ j, scalarBlock r k j * x.coeffs j = times a r.coeffs x.coeffs k
  unfold times
  rw [Finset.sum_comm (f := fun i j : Coord a =>
    if (i.val + j.val) % 2 ^ a = k.val then
      (if i.val + j.val < 2 ^ a then r.coeffs i * x.coeffs j else -(r.coeffs i * x.coeffs j))
    else 0)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (k - j)]
  · have h : ((k-j).val + j.val) % (2^a) = k.val :=
      congrArg Fin.val (sub_add_cancel k j)
    simp only [h, ↓reduceIte, scalarBlock]
    split <;> simp
  · intro i _ hi
    have h : (i.val + j.val) % (2^a) ≠ k.val := by
      intro he
      exact hi (eq_sub_iff_add_eq.mpr (Fin.ext he))
    simp [h]
  · simp

noncomputable def coeffAdd (k : Coord a) : Number a →+ Dyadic where
  toFun x := x.coeffs k
  map_zero' := rfl
  map_add' _ _ := rfl

/-- One multiplication of extension rows is one simultaneous multiplication
on the expanded dyadic rows, for every assignment to the dyadic inputs. -/
theorem flatten_mulVec [Fintype J] (M : Matrix I J (Number a)) (x : J × Coord a → Dyadic) :
    flatten M *ᵥ x = unpack (M *ᵥ pack x) := by
  funext ⟨i, k⟩
  change (∑ j : J × Coord a, scalarBlock (M i j.1) k j.2 * x j) =
    coeffAdd k (∑ j : J, M i j * pack x j)
  rw [Fintype.sum_prod_type, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact scalarBlock_mulVec (M i j) (pack x j) k

/-- Composition of extension-valued stages is preserved by flattening. -/
theorem flatten_mul [Fintype J] [Fintype K]
    (M : Matrix I J (Number a)) (N : Matrix J K (Number a)) :
    flatten (M * N) = flatten M * flatten N := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [flatten_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, flatten_mulVec, flatten_mulVec,
    pack_unpack]

theorem flatten_zero : flatten (0 : Matrix I J (Number a)) = 0 := by
  ext ⟨i,k⟩ ⟨j,t⟩
  change (if _ then (0 : Dyadic) else -0) = 0
  simp

theorem flatten_add (M N : Matrix I J (Number a)) :
    flatten (M + N) = flatten M + flatten N := by
  ext ⟨i,k⟩ ⟨j,t⟩
  change scalarBlock (M i j + N i j) k t =
    scalarBlock (M i j) k t + scalarBlock (N i j) k t
  unfold scalarBlock
  by_cases h : (k - t).val + t.val < 2^a
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte]
    exact neg_add _ _

theorem flatten_one [Fintype I] [DecidableEq I] :
    flatten (1 : Matrix I I (Number a)) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [flatten_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, unpack_pack]

/-- A dyadic entry acts diagonally on the coefficient components. -/
theorem scalarBlock_ofBase (r : Dyadic) (k j : Coord a) :
    scalarBlock (Number.ofBase a r) k j = if k = j then r else 0 := by
  by_cases hk : k = j
  · subst k
    simp [scalarBlock, Number.ofBase, j.isLt]
  · have hsub : k - j ≠ 0 := sub_ne_zero.mpr hk
    have hval : (k-j).val ≠ 0 := fun h => hsub (Fin.ext h)
    dsimp only [scalarBlock, Number.ofBase]
    simp [hk, hval]

noncomputable def flattenAddHom : Matrix I J (Number a) →+ Matrix (I × Coord a) (J × Coord a) Dyadic where
  toFun := flatten
  map_zero' := flatten_zero
  map_add' := flatten_add

theorem flatten_sub (M N : Matrix I J (Number a)) :
    flatten (M - N) = flatten M - flatten N := map_sub flattenAddHom M N

/-- Interpret an executable dyadic as a rational scalar. -/
noncomputable def toRatHom : Dyadic →+* ℚ where
  toFun := Dyadic.toRat
  map_zero' := rfl
  map_one' := rfl
  map_mul' := Dyadic.toRat_mul
  map_add' := Dyadic.toRat_add

/-- Rational matrix for use in the exact semantics of the stream pass. -/
noncomputable def flattenRat (M : Matrix I J (Number a)) : Matrix (I × Coord a) (J × Coord a) ℚ :=
  (flatten M).map toRatHom

theorem flattenRat_zero : flattenRat (0 : Matrix I J (Number a)) = 0 := by
  rw [flattenRat, flatten_zero, Matrix.map_zero _ (map_zero _)]

theorem flattenRat_one [Fintype I] [DecidableEq I] :
    flattenRat (1 : Matrix I I (Number a)) = 1 := by
  rw [flattenRat, flatten_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem flattenRat_add (M N : Matrix I J (Number a)) :
    flattenRat (M + N) = flattenRat M + flattenRat N := by
  simp only [flattenRat, flatten_add, Matrix.map_add _ (map_add _)]

theorem flattenRat_sub (M N : Matrix I J (Number a)) :
    flattenRat (M - N) = flattenRat M - flattenRat N := by
  simp only [flattenRat, flatten_sub, Matrix.map_sub _ (map_sub _)]

theorem flattenRat_mul [Fintype J] [Fintype K] (M : Matrix I J (Number a)) (N : Matrix J K (Number a)) :
    flattenRat (M * N) = flattenRat M * flattenRat N := by
  simp only [flattenRat, flatten_mul, Matrix.map_mul]

theorem flattenRat_pow [Fintype I] [DecidableEq I] (M : Matrix I I (Number a)) (b : ℕ) :
    flattenRat (M ^ b) = flattenRat M ^ b := by
  induction b with
  | zero => simp [flattenRat_one]
  | succ b ih => rw [pow_succ, pow_succ, flattenRat_mul, ih]

end PencilDescent

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectBinary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed binary rectangle weights and the one-pencil call bound -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier Matrix Finset
open scoped CyclotomicCode BigOperators Classical

variable {L b A : ℕ} {W J : Type} [Fintype W] [Fintype J] [DecidableEq W]

noncomputable abbrev Free (L b : ℕ) := FreeBitRectangle 2 L b
noncomputable abbrev Paid (L b : ℕ) := ChargedRectangle L b (L / 2)
noncomputable abbrev System (L b : ℕ) := PrimeRectangleSystem Dyadic 2 L b

end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFreeGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical endpoint plans for every free incidence of the binary system -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary

open OAI.LinearAlgebra.FiniteFourier KernelNormalization Module Matrix
open scoped Classical

noncomputable section

variable {A L b m : ℕ}
  (G : BitRoutingGeometry 2 L b)
  (R : Free L b)

noncomputable abbrev H := G.targetSpan R.val
noncomputable abbrev P := (H G R).orthogonalBilin G.form

theorem dim_add : finrank (ZMod 2) (P G R) + finrank (ZMod 2) (H G R) = G.D := by
  let s := G.sharedCharts R.val
  have eq : finrank (ZMod 2) (P G R) = s.c := by
    have e' := endpointAxisEquiv ((s.dual).trans (LinearEquiv.prodComm _ _ _)) (P G R)
      (fun x => s.mem_dual x)
    simpa using e'.finrank_eq
  rw [eq, Nat.add_comm]
  exact s.dim_eq

end
end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelRepairSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite exact search for the binary Hermite correction table

A table passes a finite matrix test over the dyadic cyclotomic coefficient
ring. The test depends only on the sign pattern and its predictor values.
The sparse Vandermonde proof supplies termination of the search even when
the winning table is very large. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RepairSearch

open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped CyclotomicCode

variable {R : Type*} [CommRing R] {W s : ℕ}

open CyclotomicCode in
noncomputable instance tableEnc {a s : ℕ} : Encodable (Table (Number a) s) :=
  inferInstanceAs (Encodable (CheckIndex s → CheckIndex s → Number a))

open CyclotomicCode in
/-- Enumerate dyadic coefficient matrices until the equation holds. The search
does not inspect any data from the transform being computed. -/
noncomputable def table {a W s : ℕ} (hW : W ≤ 2^(a+1)) (z : Number a) (hz : z ^ 2 = 1)
    (p : Fin W → Number a) (J : Finset (Fin W)) (hj : J.card ≤ s)
    (hok : ∀ i ∉ J, p i = z) : Table (Number a) s :=
  let nodes := fun i : Fin W => Number.generator a ^ i.val
  Encodable.choose (exists_certificate Number.half_two hz p nodes
    (Number.node_differences hW) J hj hok)

open CyclotomicCode in
theorem table_correct {a W s : ℕ} (hW : W ≤ 2^(a+1)) (z : Number a) (hz : z ^ 2 = 1)
    (p : Fin W → Number a) (J : Finset (Fin W)) (hj : J.card ≤ s)
    (hok : ∀ i ∉ J, p i = z) :
    let H := repairCheck (fun i : Fin W => Number.generator a ^ i.val) s
    scatter p H * table hW z hz p J hj hok * gather p H = discrepancy (Number.half a) z p :=
  by exact Encodable.choose_spec (p := fun t => scatter _ _ * t * gather _ _ = discrepancy _ _ _) _

end RepairSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PencilDescent.pack_unpack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective finite binary repair pencils

The certificate checks the clock power on the complete finite sign cube.
It reads its predicted scalar on the first diagonal entry and counts every
shift at which this scalar differs from the target. No symbolic polynomial,
basis-choice algorithm, or numerical estimate is needed by the search. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilSearch

open OAI.LinearAlgebra.FiniteFourier CyclotomicCode Matrix

/-- A constant matrix and one query matrix per axis at each shifted batch. -/
noncomputable abbrev Coefficients (a m h b : ℕ) :=
  Signature m → Option (Fin m) → Clock h b → Clock h b → Number a

variable {a m h b : ℕ}

noncomputable def sign (a : ℕ) (e : ZMod 2) : Number a := (-1) ^ e.val

noncomputable def target (a : ℕ) (k : Signature m) : Number a := ∏ j, sign a (k j)

noncomputable def stage (A : Coefficients a m h b) (k β : Signature m) :
    Matrix (Clock h b) (Clock h b) (Number a) :=
  Matrix.of (A β none) + ∑ j, sign a (k j) • Matrix.of (A β (some j))

/-- One scalar per shift, independent of the clock input row. -/
noncomputable def prediction [NeZero b] (A : Coefficients a m h b) (k β : Signature m) : Number a :=
  (stage A k β ^ b) 0 0

noncomputable def failures [NeZero b] (A : Coefficients a m h b) (k : Signature m) : Finset (Signature m) :=
  Finset.univ.filter fun β => prediction A k β ≠ target a k

noncomputable def Good [NeZero b] (A : Coefficients a m h b) : Prop :=
  (∀ k β, stage A k β ^ b = prediction A k β • 1) ∧
  ∀ k, (failures A k).card ≤ 2 ^ m / (2 * m ^ 3)

noncomputable instance instDecidablePredCoefficientsGood [NeZero b] : DecidablePred (Good (a := a) (m := m) (h := h) (b := b)) :=
  fun _ => inferInstanceAs <| Decidable ((_ ∧ _) : Prop)

theorem two_unit : IsUnit (2 : Number a) :=
  isUnit_iff_exists_inv'.mpr ⟨_, Number.half_two⟩

theorem clock_root {d : ℕ} (hd : d ≤ a+1) :
    ∃ ξ : Number a, IsPrimitiveRoot ξ (2^d) ∧
      ∀ k, 0 < k → k < 2^d → IsUnit (ξ^k - 1) := by
  have hu : IsUnit (2 : Dyadic) :=
    isUnit_iff_exists_inv'.mpr ⟨Dyadic.ofIntWithPrec 1 1, by decide⟩
  have hs : ∑ i ∈ Finset.range 2, (-1 : Dyadic)^i = 0 := by simp
  obtain ⟨hp, h⟩ := primeCyclotomicRoot_power_data (ζ := (-1 : Dyadic)) (p := 2) a d hd hu (by simp) hs
  let f := (Number.ringEquiv a).symm
  exact ⟨_, hp.map_of_injective (f := f) f.injective, fun k hk hk' => by
    simpa only [map_sub, map_pow, map_one] using (h k hk hk').map f⟩

theorem sign_root : IsPrimitiveRoot (-1 : Number a) 2 := by
  obtain ⟨hp, hh⟩ := primeCyclotomicRoot_power_data (ζ := (-1 : Dyadic)) (p := 2) a 1 (by omega)
    (isUnit_iff_exists_inv'.mpr ⟨Dyadic.ofIntWithPrec 1 1, by decide⟩) (by simp) (by simp)
  have h : IsPrimitiveRoot (-1 : Extension a) 2 := by
    simpa only [Nat.add_one_sub_one, primeCyclotomicRoot_pow, map_neg, map_one, pow_one] using hp
  apply IsPrimitiveRoot.of_map_of_injective (f := Number.ringEquiv a) _ (Number.ringEquiv a).injective
  simpa only [map_neg, map_one] using h

noncomputable instance instPrimeSpectrumOrthogonalNumber : PrimeSpectrumOrthogonal (sign_root (a := a)) :=
  PrimeSpectrumOrthogonal.of_unit_sub _ (by
    intro k hk hk'
    have : k = 1 := by omega
    subst k
    simpa [show (-1 : Number a) - 1 = -2 by ring] using (two_unit (a := a)).neg)

theorem good_of_symbolic [NeZero b] (hm : 2 ≤ m)
    (p : PrimeRepairPencil 2 m b (sign_root (a := a))) :
    ∃ A : Coefficients a m (primeClockDigits 2 m b) b, Good A := by
  let A : Coefficients a m (primeClockDigits 2 m b) b :=
    fun β j => match j with
      | none => p.A₀ β
      | some i => p.A β i 1
  let val (k β : Signature m) : Number a :=
    MvPolynomial.eval (queryPowerValues sign_root k)
      (countPredictor sign_root β (repairWindowLower 2 m) (repairWindowDegree 2 m))
  have hstage (k β : Signature m) :
      stage A k β = (p.L β).map (MvPolynomial.eval (queryPowerValues sign_root k)) := by
    rw [p.stage]
    have hsum : Finset.univ.erase (0 : ZMod 2) = {1} := by decide
    simp [A, stage, hsum, queryPowerValues, sign, digitPhase_apply, Matrix.of]
    rfl
  have hp (k β : Signature m) : stage A k β ^ b = val k β • 1 := by
    rw [hstage]
    exact specialize_matrix_root _ (p.power β)
  have hv (k β : Signature m) : prediction A k β = val k β := by
    simp only [prediction, hp, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  refine ⟨A, (fun k β => (hp k β).trans (congrArg (· • 1) (hv k β).symm)), fun k => ?_⟩
  apply (Finset.card_le_card ?_).trans (exceptionalShifts_card_le (by decide : 2 ≤ 2) hm k)
  intro β hβ
  by_contra hn
  have hwin : (shiftedCount k β : ℤ) ∈ Set.Icc (repairWindowLower 2 m) (repairWindowUpper 2 m) := by
    simpa [exceptionalShifts] using hn
  have hcount : val k β = target a k := by
    apply eval_countPredictor_of_orthogonal sign_root two_unit
    · exact hwin.1
    · simpa only [repairWindowLower_add_degree] using hwin.2
  exact (Finset.mem_filter.mp hβ).2 ((hv k β).trans hcount)

/-- A concrete search terminates for any power-of-two clock that is long
enough for the count window and available in the chosen coefficient ring. -/
theorem exists_good {d : ℕ} (hd : d ≤ a+1) (hdegree : repairWindowDegree 2 m ≤ 2^d)
    (hm : 2 ≤ m) :
    ∃ A : Coefficients a m (primeClockDigits 2 m (2^d)) (2^d), Good A := by
  obtain ⟨ξ, hξ, hu⟩ := clock_root hd
  obtain ⟨p⟩ := exists_primeRepairPencil (ζ := (-1 : Number a)) sign_root hξ.pow_eq_one hu hdegree
  exact good_of_symbolic hm p

/-- Run the finite signature tests on successive coefficient arrays. The
matrices can be generated before the first call at any column length. -/
noncomputable def generate {d : ℕ} (hd : d ≤ a+1) (hdegree : repairWindowDegree 2 m ≤ 2^d)
    (hm : 2 ≤ m) : Coefficients a m ((2^d+1)^(m*2)) (2^d) :=
  Encodable.choose (p := Good (a := a) (m := m) (h := (2^d+1)^(m*2)) (b := 2^d)) (exists_good hd hdegree hm)

theorem generate_good {d : ℕ} (hd : d ≤ a+1) (hdegree : repairWindowDegree 2 m ≤ 2^d)
    (hm : 2 ≤ m) : Good (generate hd hdegree hm) :=
  Encodable.choose_spec (p := Good (a := a) (m := m) (h := (2^d+1)^(m*2)) (b := 2^d)) (exists_good hd hdegree hm)

end PencilSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelRepairBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PencilDescent.pack_unpack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked generation of the full binary repair batch

The clock rows of each shift are independent input rows. Both the physical
numbering of these rows and the order of the two check blocks are fixed
before the frequency label or the number of columns is supplied. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilSearch

open CyclotomicCode OAI.LinearAlgebra.FiniteFourier
open scoped CyclotomicCode

/-- Enumerate one row for each shift and each clock state. -/
noncomputable def rowIndex (m h b : ℕ) : Signature m × Clock h b ≃ Fin (rowCount m h b) :=
  Encodable.fintypeEquivFin.trans (finCongr (by simp [Signature, Clock, rowCount, ZMod.card]))

/-- Exactly those numbered rows whose predictor multiplier is incorrect at `k`. -/
noncomputable def badRows {a m h b : ℕ} [NeZero b] (A : Coefficients a m h b) (k : Signature m) :
    Finset (Fin (rowCount m h b)) :=
  ((failures A k) ×ˢ (Finset.univ : Finset (Clock h b))).map (rowIndex m h b).toEmbedding

theorem badRows_card_le {a m h b : ℕ} [NeZero b] (A : Coefficients a m h b) (hA : Good A)
    (k : Signature m) (hm : 2 ≤ m) :
    (badRows A k).card ≤ rowCount m h b / (2 * m^3) := by
  have hpos : 0 < 2*m^3 := by positivity
  have hmul := (Nat.le_div_iff_mul_le hpos).mp (hA.2 k)
  apply (Nat.le_div_iff_mul_le hpos).mpr
  simpa [badRows, rowCount, Clock, Nat.mul_right_comm] using Nat.mul_le_mul_right (b^h) hmul

theorem good_row_value {a m h b : ℕ} [NeZero b] (A : Coefficients a m h b)
    (k : Signature m) (i : Fin (rowCount m h b)) (hi : i ∉ badRows A k) :
    prediction A k ((rowIndex m h b).symm i).1 = target a k := by
  by_contra hbad
  apply hi
  apply Finset.mem_map.mpr
  exact ⟨(rowIndex m h b).symm i, Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩, Finset.mem_univ _⟩,
    (rowIndex m h b).apply_symm_apply i⟩

theorem target_sq (a : ℕ) {m : ℕ} (k : Signature m) : target a k ^ 2 = 1 := by
  rw [target, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j _
  rw [sign, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Generate the correction matrix from the tested values of the actual
pencil. The size of the matrix uses the worst-case count across signatures. -/
noncomputable def correction {a m h b : ℕ} [NeZero b] (hm : 2 ≤ m)
    (hW : rowCount m h b ≤ 2^(a+1)) (A : Coefficients a m h b) (hA : Good A)
    (k : Signature m) : RepairSearch.Table (Number a) (rowCount m h b / (2*m^3)) :=
  RepairSearch.table hW (target a k) (target_sq a k)
    (fun i => prediction A k ((rowIndex m h b).symm i).1)
    (badRows A k) (badRows_card_le A hA k hm) (good_row_value A k)

end PencilSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelGeneratedRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One generated binary pencil and correction table for all column counts

For a given query count `m` this module constructs one set of coefficients
over a fixed finite free dyadic algebra. The `4*b` stages use the same one
affine pencil. The only spectral conversions occur on the two blocks of
check rows, each of size at most the total width divided by `2*m^3`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilSearch

open CyclotomicCode OAI.LinearAlgebra.FiniteFourier

/-- All coefficients in the ordinary query pencil for the batch. -/
noncomputable def batchPencil (m : ℕ) (hm : 2 ≤ m) :
    Coefficients (batchExponent m) m (clockDigits m) (clockPeriod m) :=
  generate (extensionExponent_clock _ _) (degree_le_clockPeriod m) hm

theorem batchPencil_good (m : ℕ) (hm : 2 ≤ m) : Good (batchPencil m hm) :=
  generate_good _ _ _

/-- The computed table of signed dyadic coefficient vectors at signature `k`. -/
noncomputable def batchTable (m : ℕ) (hm : 2 ≤ m) (k : Signature m) :
    RepairSearch.Table (Number (batchExponent m)) (batchChecks m) :=
  correction hm (extensionExponent_nodes _ _) (batchPencil m hm) (batchPencil_good m hm) k

end PencilSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serial composition of rational column transfer matrices

A transition in the composite sums over the middle address letter. The
Kronecker product retains each component's finite state. At a fixed width
the resulting series sums over entire middle addresses, as required for
ordinary matrix composition on a stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv.Series

open Matrix
open scoped Matrix Kronecker

variable {O J I : Type*} [Fintype J]

theorem dot_tensor {S T : Type*} [Fintype S] [Fintype T]
    (u v : S → ℚ) (x y : T → ℚ) :
    tensorVec u x ⬝ᵥ tensorVec v y = (u ⬝ᵥ v) * (x ⬝ᵥ y) := by
  unfold dotProduct tensorVec
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  congr! 2 with i j
  ring

theorem mulVec_tensor {S T : Type*} [Fintype S] [Fintype T]
    (P : Matrix S S ℚ) (Q : Matrix T T ℚ) (v : S → ℚ) (y : T → ℚ) :
    (P ⊗ₖ Q) *ᵥ tensorVec v y = tensorVec (P *ᵥ v) (Q *ᵥ y) := by
  funext ⟨i,j⟩
  exact dot_tensor (P i) v (Q j) y

end KernelAutomatonEquiv.Series

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite column series for a parity-indexed selector

A state records one bit per query. A matching pair of address columns updates the
bits simultaneously. The final state selects an exact coefficient from the table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv

open Matrix
open scoped Matrix

variable {X : Type*} [DecidableEq X] {q : ℕ}

theorem phaseStep (tests : X → Fin q → ZMod 2)
    (a : X × X) (s : Fin q → ZMod 2) (v : Fin (2^q) → ℚ) :
    ((nextMatrix tests a) *ᵥ v) (encodeState q s) =
      if a.1 = a.2 then v (encodeState q (s + tests a.2)) else 0 := by
  by_cases h : a.1 = a.2 <;>
    simp [nextMatrix, mulVec, dotProduct, h, ite_mul]

theorem phaseTail (tests : X → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → ℚ)
    (l : List (X × X)) (s : Fin q → ZMod 2) :
    (((l.map (nextMatrix tests)).prod) *ᵥ
      (fun i => table ((encodeState q).symm i))) (encodeState q s) =
      if l.map Prod.fst = l.map Prod.snd then table (s + (l.map (tests ∘ Prod.snd)).sum)
      else 0 := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, phaseStep, ih]
    have heads : (a :: l).map Prod.fst = (a :: l).map Prod.snd ↔
        a.1 = a.2 ∧ l.map Prod.fst = l.map Prod.snd := List.cons.injEq .. |>.to_iff
    by_cases h : a.1 = a.2
    · by_cases k : l.map Prod.fst = l.map Prod.snd
      · rw [ite_eq_left h, ite_eq_left k, ite_eq_left (heads.mpr ⟨h, k⟩)]
        simp [add_assoc]
      · rw [ite_eq_left h, ite_eq_right k, ite_eq_right (fun ht => k (heads.mp ht).2)]
    · rw [ite_eq_right h, ite_eq_right (fun ht => h (heads.mp ht).1)]

/-- All columns must agree, and a matching address selects the entry with exponent
tuple equal to its columnwise sum in the vector space over two elements. -/
theorem eval_phaseSeries (tests : X → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → ℚ)
    {n : ℕ} (y x : Fin n → X) :
    (phaseSeries tests table).eval (List.ofFn fun c => (y c, x c)) =
      if y = x then table (∑ c, tests (x c)) else 0 := by
  unfold Series.eval weight
  let l := List.ofFn fun c => (y c, x c)
  change (∑ i, (if i = encodeState q 0 then (1 : ℚ) else 0) *
    (((l.map (nextMatrix tests)).prod *ᵥ (fun j => table ((encodeState q).symm j))) i)) = _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  rw [phaseTail]
  simp [l, List.map_ofFn, Function.comp_def, List.sum_ofFn]

end KernelAutomatonEquiv

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassSaving
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Strict recursive saving of the generated binary repair

One label runs the full pencil on all coefficient components. Across labels
the two incidence lists and the charged rectangles bound a stage. Full
spectral conversions apply only to the two check banks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassSaving

open OAI.LinearAlgebra.FiniteFourier PencilSearch
open scoped CyclotomicCode

/-- Pick the actual dyadically weighted rectangle system, with the minimum
arity and number of independent rows needed by the template enumeration. -/
theorem exists_system {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ L b m : ℕ, 2 ≤ L ∧ 1 ≤ b ∧ 2 ≤ m ∧ m ≡ 1 [MOD 2] ∧
      ∃ G : PrimeRectangleSystem Dyadic 2 L b,
        5 ≤ axes m G.D ∧ 2 ≤ labels L b * expandedWidth m ∧
        ∀ stage calls : ℕ, stage ≤ stageBound L b m G.D → calls ≤ callBound L b m G.D stage →
          (calls : ℝ)/(labels L b * expandedWidth m : ℕ) < (axes m G.D : ℝ)^θ := by
  obtain ⟨L,b,m,hL,hb,hm,hmod,h⟩ := exists_parameters hθ
  have htwo : IsUnit (2 : Dyadic) :=
    isUnit_iff_exists_inv'.mpr ⟨Dyadic.ofIntWithPrec 1 1, by decide⟩
  obtain ⟨G⟩ := exists_primeRectangleSystem Dyadic 2 L b htwo
  have hd := G.dimension_pos
  have hm3 : 3 ≤ m := by
    change m % 2 = 1 % 2 at hmod
    omega
  refine ⟨L,b,m,hL,hb,hm,hmod,G,by unfold axes; omega,?_,h G.D hd G.dimension_le⟩
  have he : 0 < 2 ^ batchExponent m := by positivity
  have hn : 0 < labels L b := by unfold labels; positivity
  exact (two_le_batchWidth hm).trans ((Nat.le_mul_of_pos_right _ he).trans (Nat.le_mul_of_pos_left _ hn))

end KernelPassSaving

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassLabelBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local row operations on many independently indexed labels
The row mixes and finite value tables are gathered and scattered by label.
Spectral conversion charges each physical check row exactly once. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

variable {A h i o N K U : ℕ} {L : Type*}

theorem doubleIndex_left (e : L × Fin i ≃ Fin K) (v : L) (j : Fin i) :
    doubleIndex e (v,Fin.castAdd i j) = Fin.castAdd K (e (v,j)) := by
  change finSumFinEquiv ((e.sumCongr e) ((Equiv.prodSumDistrib _ _ _) (v,
    finSumFinEquiv.symm (finSumFinEquiv (.inl j))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem doubleIndex_right (e : L × Fin i ≃ Fin K) (v : L) (j : Fin i) :
    doubleIndex e (v,Fin.natAdd i j) = Fin.natAdd K (e (v,j)) := by
  change finSumFinEquiv ((e.sumCongr e) ((Equiv.prodSumDistrib _ _ _) (v,
    finSumFinEquiv.symm (finSumFinEquiv (.inr j))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelRepairCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.checkEquiv_left _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.checkEquiv_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational component rows of the generated Hermite correction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RepairCoordinates

open Matrix CyclotomicCode RepairSearch PencilDescent
open scoped CyclotomicCode

variable {R : Type*} [CommRing R] {W s a : ℕ}

theorem diagonal_base (r : Dyadic) :
    flattenRat (diagonal (fun _ : Fin W => Number.ofBase a r)) =
      r.toRat • (1 : Matrix (Fin W × Coord a) (Fin W × Coord a) ℚ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change (scalarBlock ((diagonal (fun _ : Fin W => Number.ofBase a r)) i j) k l).toRat = _
  by_cases hij : i = j
  · subst i
    rw [diagonal_apply_eq, scalarBlock_ofBase]
    by_cases hkl : k = l <;> simp [hkl]
  · rw [diagonal_apply_ne _ hij]
    have hz : scalarBlock (0 : Number a) k l = 0 := by
      unfold scalarBlock
      split <;> simp [show (0 : Number a).coeffs = 0 from rfl]
    simp [hz, hij]

/-- Descent of the Hermite matrix identity to arbitrarily assigned rational
ground coordinates. Every basis coefficient of every input row is independent. -/
theorem action (z : Dyadic) (p : Fin W → Number a) (H : Matrix (Fin s) (Fin W) (Number a))
    (t : Table (Number a) s)
    (ht : scatter p H * t * gather p H =
      discrepancy (Number.half a) (Number.ofBase a z) p)
    (x : Fin W × Coord a → ℚ) :
    let B := flattenRat (diagonal p)
    let G := flattenRat H
    let S := flattenRat Hᵀ
    let px := B *ᵥ x
    let pred := G *ᵥ px
    let orig := G *ᵥ x
    let u := S *ᵥ (flattenRat t.toBlocks₁₁ *ᵥ pred + flattenRat t.toBlocks₁₂ *ᵥ orig)
    let v := S *ᵥ (flattenRat t.toBlocks₂₁ *ᵥ pred + flattenRat t.toBlocks₂₂ *ᵥ orig)
    px - (1/2 : ℚ) • (B *ᵥ (B *ᵥ px) - px) - B *ᵥ u + v = z.toRat • x := by
  have he := certificate_matrix _ _ _ _ _ ht
  dsimp only at he
  have hd := congrArg flattenRat he
  simp only [flattenRat_add, flattenRat_sub, flattenRat_mul, Number.half, diagonal_base] at hd
  have hh := congrArg toRatHom (show Dyadic.ofIntWithPrec 1 1 * 2 = 1 by decide)
  simp only [map_mul, map_ofNat, map_one] at hh
  change (Dyadic.ofIntWithPrec 1 1).toRat * 2 = 1 at hh
  have hu : (Dyadic.ofIntWithPrec 1 1).toRat = 1/2 := by linarith
  have hv := Matrix.ext_iff_mulVec.mp hd x
  dsimp only
  simpa only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_sub, hu, smul_sub]
    using hv

open PencilSearch OAI.LinearAlgebra.FiniteFourier

/-- The product of all query signs, on the ground ring. -/
noncomputable def baseTarget {m : ℕ} (k : Signature m) : Dyadic := ∏ j, (-1 : Dyadic) ^ (k j).val

theorem ofBase_target (a : ℕ) {m : ℕ} (k : Signature m) :
    Number.ofBase a (baseTarget k) = target a k := by
  apply (Number.ringEquiv a).injective
  change Number.value (Number.ofBase a (baseTarget k)) = (Number.ringEquiv a) (target a k)
  rw [Number.value_ofBase]
  simp only [baseTarget, target, sign, map_prod, map_pow, map_neg, map_one]

theorem baseTarget_rat {m : ℕ} (k : Signature m) :
    (baseTarget k).toRat = ∏ j, (-1 : ℚ) ^ (k j).val := by
  change toRatHom _ = _
  simp only [baseTarget, map_prod, map_pow, map_neg, map_one]

noncomputable def generatedPrediction {m : ℕ} (hm : 2 ≤ m) (k : Signature m) :
    Fin (batchWidth m) → Number (batchExponent m) :=
  fun i => prediction (batchPencil m hm) k ((rowIndex m (clockDigits m) (clockPeriod m)).symm i).1

noncomputable def generatedChecks (m : ℕ) :
    Matrix (Fin (batchChecks m)) (Fin (batchWidth m)) (Number (batchExponent m)) :=
  repairCheck (fun i => Number.generator (batchExponent m) ^ i.val) (batchChecks m)

theorem generated_certificate {m : ℕ} (hm : 2 ≤ m) (k : Signature m) :
    scatter (generatedPrediction hm k) (generatedChecks m) * batchTable m hm k *
        gather (generatedPrediction hm k) (generatedChecks m) =
      discrepancy (Number.half (batchExponent m)) (Number.ofBase _ (baseTarget k))
        (generatedPrediction hm k) := by
  rw [ofBase_target]
  exact table_correct (extensionExponent_nodes _ _) _ (target_sq _ k) _ _
    (badRows_card_le (batchPencil m hm) (batchPencil_good m hm) k hm)
    (good_row_value (batchPencil m hm) k)

end RepairCoordinates

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.checkEquiv_left _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.checkEquiv_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binary query pencil on independent rational component rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilCoordinates

open Matrix CyclotomicCode PencilSearch PencilDescent RepairCoordinates

variable {m h b a W : ℕ}

/-- Install one independent clock matrix at every shift, then enumerate the
pairs by the same numbering used for the correction table. -/
noncomputable def assemble (e : Signature m × Clock h b ≃ Fin W) :
    (Signature m → Matrix (Clock h b) (Clock h b) (Number a)) →+*
      Matrix (Fin W) (Fin W) (Number a) :=
  (reindexRingEquiv (Number a) ((Equiv.prodComm _ _).trans e)).toRingHom.comp
    (blockDiagonalRingHom _ _ _)

theorem assemble_entry (e : Signature m × Clock h b ≃ Fin W)
    (M : Signature m → Matrix (Clock h b) (Clock h b) (Number a)) (i j : Fin W) :
    assemble e M i j = if (e.symm i).1 = (e.symm j).1 then
      M (e.symm i).1 (e.symm i).2 (e.symm j).2 else 0 := rfl

/-- Coefficients across the numbered rows of one constant or query term. -/
noncomputable def indexedCoefficient (e : Signature m × Clock h b ≃ Fin W) (A : Coefficients a m h b)
    (q : Option (Fin m)) : Matrix (Fin W) (Fin W) (Number a) :=
  assemble e fun β => Matrix.of (A β q)

noncomputable def flattenHom (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I (Number a) →+* Matrix (I × Coord a) (I × Coord a) ℚ where
  toFun := flattenRat
  map_zero' := flattenRat_zero
  map_one' := flattenRat_one
  map_add' := flattenRat_add
  map_mul' := flattenRat_mul

/-- At a frequency with signature `k`, each query term acts by its rational sign. -/
noncomputable def rationalStage (e : Signature m × Clock h b ≃ Fin W) (A : Coefficients a m h b)
    (k : Signature m) : Matrix (Fin W × Coord a) (Fin W × Coord a) ℚ :=
  flattenRat (indexedCoefficient e A none) +
    ∑ j, ((-1 : ℚ) ^ (k j).val) • flattenRat (indexedCoefficient e A (some j))

theorem stage_blocks (A : Coefficients a m h b) (k : Signature m) :
    (fun β => stage A k β) =
      (fun β => Matrix.of (A β none)) + ∑ j, (-1 : ℤ) ^ (k j).val •
        (fun β => Matrix.of (A β (some j))) := by
  funext β
  simp only [stage, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Int.cast_smul_eq_zsmul (Number a)]
  simp [sign]

theorem rationalStage_eq (e : Signature m × Clock h b ≃ Fin W)
    (A : Coefficients a m h b) (k : Signature m) :
    rationalStage e A k = flattenRat (assemble e (fun β => stage A k β)) := by
  let F := (flattenHom (a := a) (Fin W)).comp (assemble e)
  change _ = F (fun β => stage A k β)
  rw [stage_blocks, map_add, map_sum]
  unfold rationalStage
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
  simp [F, flattenHom, indexedCoefficient]

theorem assemble_diagonal (e : Signature m × Clock h b ≃ Fin W)
    (p : Signature m → Number a) :
    assemble e (fun β => p β • 1) = diagonal (fun i => p (e.symm i).1) := by
  ext i j
  rw [assemble_entry]
  by_cases hij : i = j
  · simp [hij]
  · have hn : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    by_cases h₁ : (e.symm i).1 = (e.symm j).1
    · have h₂ : (e.symm i).2 ≠ (e.symm j).2 := fun hh => hn (Prod.ext h₁ hh)
      simp [hij, h₁, h₂]
    · simp [hij, h₁]

/-- After the prescribed number of stages, the spectral action on the
numbered rational rows is the matrix of their predicted multipliers. -/
theorem rationalStage_pow [NeZero b] (e : Signature m × Clock h b ≃ Fin W)
    (A : Coefficients a m h b) (hA : Good A) (k : Signature m) :
    rationalStage e A k ^ b =
      flattenRat (diagonal (fun i => prediction A k (e.symm i).1)) := by
  rw [rationalStage_eq, ← flattenRat_pow, ← map_pow]
  congr 1
  rw [← assemble_diagonal e (prediction A k)]
  congr 1
  funext β
  exact hA.1 k β

end PencilCoordinates

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilSpectralTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral action of both compressed check banks in dyadic coordinates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilDyadicMix

open CyclotomicCode PencilDescent KernelPass Matrix
open scoped CyclotomicCode

variable {A h m a s : ℕ}

noncomputable def merge (v w : Fin s × Coord a → ℚ) : (Fin s ⊕ Fin s) × Coord a → ℚ :=
  fun p => p.1.elim (fun i => v (i,p.2)) (fun j => w (j,p.2))

end PencilDyadicMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRepairAssembly
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral action of the finite Hermite pass program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset

variable {A h w s : ℕ} {I J : Type*}

open CyclotomicCode PencilDyadicMix PencilDescent

open PencilSearch PencilCoordinates RepairCoordinates

noncomputable def stageMatrix {m : ℕ} (hm : 2 ≤ m) (k : Signature m) :=
  rationalStage (rowIndex m (clockDigits m) (clockPeriod m)) (batchPencil m hm) k

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassStageFrequency
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Labelwise frequency action of the routed binary predictor

The rectangle program numbers its entire row bank at once. The repair
program numbers a label, an extension row, and its basis component in order.
Their exact frequency semantics agree through the fixed row permutation. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset PencilSearch PencilDescent CyclotomicCode

variable {A h m N : ℕ} {L : Type} [Fintype L] [DecidableEq L]

noncomputable abbrev StageRow (m : ℕ) := Fin (batchWidth m) × Coord (batchExponent m)

/-- Number the labels, then the extension rows, then their basis components. -/
noncomputable def stageIndex (e : L ≃ Fin N) (m : ℕ) : L × StageRow m ≃ Fin (N*Plan.basisWidth m) :=
  (e.prodCongr finProdFinEquiv).trans finProdFinEquiv

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableDyadic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive dyadic arithmetic for template validation

A signed numerator is the difference of two naturals. Keeping both parts
makes multiplication and sign change primitive recursive on product codes.
The last natural is the exponent of the power-of-two denominator. Equality
compares cross products and therefore permits unreduced representations. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableDyadic

theorem primrec_equal : Primrec₂ equal :=
  Primrec.eq.decide.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pos .fst) (denom .snd))
      (Primrec.nat_mul.comp (minus .snd) (denom .fst)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pos .snd) (denom .fst))
      (Primrec.nat_mul.comp (minus .fst) (denom .snd)))

end KernelComputableDyadic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableAddressLeaves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive entries of the local binary Walsh and routing leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableAddress

open KernelPass Finset


variable {X : Type*} [Primcodable X]

theorem primrec_target {A h b i y x : X → ℕ} (hA : Primrec A) (hh : Primrec h)
    (hb : Primrec b) (hi : Primrec i) (hy : Primrec y) (hx : Primrec x) :
    Primrec (fun u => target (A u) (h u) (b u) (i u) (y u) (x u)) := by
  have inner := primrec_rangeProduct (hA.comp (Primrec.fst (β := ℕ)))
    (primrec_pairCode ((primrec_letter (hA.comp Primrec.fst) (hy.comp Primrec.fst) Primrec.snd).comp Primrec.fst)
      ((primrec_letter (hA.comp Primrec.fst) (hx.comp Primrec.fst) Primrec.snd).comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.ite (Primrec.eq.comp hi hb) (primrec_rangeProduct hh inner.to₂) (Primrec.const KernelComputableDyadic.zero)

end KernelComputableAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableWidthCheck
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive finite-matrix test for a binary program

The uniform validator checks every entry up to the syntactic width cutoff.
Both the ideal target and the candidate use the same row-major and base-four
address order. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open KernelComputableAddress KernelComputableMatrix

noncomputable instance instDecidableMatrixMatches (A W h : ℕ) (t : Table) : Decidable (matrixMatches A W h t) :=
  inferInstanceAs (Decidable (∀ r < W*volume A h, ∀ c < W*volume A h, entryMatches A W h t r c))

theorem primrec_volume {X : Type*} [Primcodable X] {A h : X → ℕ}
    (hA : Primrec A) (hh : Primrec h) : Primrec fun x => volume (A x) (h x) :=
  primrec_pow (primrec_pow (Primrec.const 4) hA) hh

theorem primrec_entryMatches {X : Type*} [Primcodable X] {A W h r c : X → ℕ} {t : X → Table}
    (hA : Primrec A) (hW : Primrec W) (hh : Primrec h) (ht : Primrec t) (hr : Primrec r) (hc : Primrec c) :
    PrimrecPred fun x => entryMatches (A x) (W x) (h x) (t x) (r x) (c x) := by
  let hV := primrec_volume hA hh
  exact Primrec.eq.comp (KernelComputableDyadic.primrec_equal.comp (primrec_entry
    (Primrec.nat_mul.comp hW hV) ht hr hc) (primrec_target hA hh (Primrec.nat_div.comp hr hV)
      (Primrec.nat_div.comp hc hV) (Primrec.nat_mod.comp hr hV) (Primrec.nat_mod.comp hc hV)))
    (Primrec.const true)

theorem primrec_matrixMatches {X : Type*} [Primcodable X] {A W h : X → ℕ} {t : X → Table}
    (hA : Primrec A) (hW : Primrec W) (hh : Primrec h) (ht : Primrec t) :
    PrimrecPred fun x => matrixMatches (A x) (W x) (h x) (t x) := by
  have hn := Primrec.nat_mul.comp hW (primrec_volume hA hh)
  apply primrec_ball hn
  apply primrec_ball (hn.comp Primrec.fst)
  exact primrec_entryMatches (hA.comp (Primrec.fst.comp Primrec.fst))
    (hW.comp (Primrec.fst.comp Primrec.fst)) (hh.comp (Primrec.fst.comp Primrec.fst))
    (ht.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd

noncomputable instance instDecidableAllWidths (A W bound : ℕ) (u : ℕ → Table) : Decidable (allWidths A W bound u) :=
  inferInstanceAs (Decidable (∀ h < bound+1, matrixMatches A W h (u h)))

theorem primrec_allWidths {X : Type*} [Primcodable X] {A W bound : X → ℕ} {t : X → ℕ → Table}
    (hA : Primrec A) (hW : Primrec W) (hb : Primrec bound) (ht : Primrec₂ t) :
    PrimrecPred fun x => allWidths (A x) (W x) (bound x) (t x) := by
  apply primrec_ball (Primrec.succ.comp hb)
  exact primrec_matrixMatches (hA.comp Primrec.fst) (hW.comp Primrec.fst) Primrec.snd ht

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableTemplateSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Certified search for the finite normalized template in a uniform program

Natural numbers enumerate an arity and a finite list of raw instructions.
The finite shape, call-count and bounded width checks are primitive recursive;
an unbounded search therefore gives a computable function of the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax
open KernelComputableMatrix

noncomputable instance instDecidableCheck (num den A : ℕ) (s : Shape) (u : ℕ → Table) : Decidable (check num den A s u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ allWidths A s.1.1 s.2.2 u))

theorem primrec_check {X : Type*} [Primcodable X] {num den A : X → ℕ} {s : X → Shape} {t : X → ℕ → Table}
    (hn : Primrec num) (hd : Primrec den) (hA : Primrec A) (hs : Primrec s) (ht : Primrec₂ t) :
    PrimrecPred fun x => check (num x) (den x) (A x) (s x) (t x) := by
  have wi := Primrec.fst.comp (Primrec.fst.comp hs)
  have wo := Primrec.snd.comp (Primrec.fst.comp hs)
  have calls := Primrec.fst.comp (Primrec.snd.comp hs)
  have bound := Primrec.snd.comp (Primrec.snd.comp hs)
  have contract := Primrec.nat_lt.comp (Generator.primrecNatPow.comp calls hd)
    (Primrec.nat_mul.comp (Generator.primrecNatPow.comp wi hd) (Generator.primrecNatPow.comp hA hn))
  exact (Primrec.nat_le.comp (Primrec.const 5) hA).and <|
    (Primrec.nat_le.comp (Primrec.const 2) wi).and <| (Primrec.eq.comp wo wi).and <|
    contract.and (primrec_allWidths hA wi bound ht)

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates of a physical nonterminal Walsh node -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode

noncomputable abbrev axisSize (a : ℕ) (s : Shape) := 2^((a+1)*(2*((a+1)^(s.level-1))))

theorem inner_eq (a : ℕ) (s : Shape) (hl : 0 < s.level) :
    PhysicalWalshNode.inner (a+1) s = axisSize a s * s.suff := by
  have he : 2*(a+1)^s.level = (a+1)*(2*(a+1)^(s.level-1)) := by
    nth_rw 1 [← Nat.sub_add_cancel hl]
    rw [pow_succ]; ring
  simp only [PhysicalWalshNode.inner, grow, axisSize, he]

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unitary target and roundoff of the physical two-bit base

The split permutation sends an ordinal to its two-bit digit and a spectator
ordinal. On these addresses the ideal pass is the normalized four-point
Walsh matrix tensored with the identity on the spectator. This yields one
Euclidean error bound over all physical records and a sufficient global
headroom condition at the base call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open Matrix Kronecker KernelPass IntegerMultiplication SynchronizedPadding

noncomputable section

/-- The actual encoded value at one physical ordinal. -/
noncomputable def recordAt {P B w : ℕ} (x : Field P B w) (t : Fin (P*4*B)) : Dusk.Grain w :=
  x t.divNat.divNat t.divNat.modNat t.modNat

@[simp] theorem flat_records {P B w : ℕ} (x : Field P B w) :
    flat x = List.ofFn (fun t => Dusk.mark (recordAt x t)) := rfl

end
end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateThreshold
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable input-length guard for the selected Walsh precision -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open Filter DigitPacking ProductRecovery KernelPass.ComputableSyntax

theorem widthGuard_addressBits {base k n : ℕ} (h : widthGuard base k ≤ n) : 1024+k ≤ addressBits n := by
  have hn : 2 ≤ n := (widthGuard_ge base k).1.trans h
  have big : 2^(2*(1024+k)) < n := by unfold widthGuard at h; omega
  have wd : 2*(1024+k) < width n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr big
  have := width_le_twice_addressBits hn
  omega

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedStageAdjoint
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adjoint physical stage descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPadding SynchronizedPair

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A S : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

omit [∀ i, Fintype (A i)] [∀ i, Fintype (S i)] in
/-- The reversed stream uses the same three physical slot types. -/
theorem GlobalStage.adjoint {bits : ∀ i, A i ≃ Fin 2 × S i} {M : Matrix (∀ i, A i) (∀ i, A i) ℂ}
    (hm : GlobalStage bits M) : GlobalStage bits Mᴴ := by
  classical
  cases hm with
  | permutation p =>
    have e : (((Equiv.piCongrRight p).toPEquiv.toMatrix : Matrix _ _ ℂ)ᴴ) =
        (Equiv.piCongrRight (fun i => (p i).symm)).toPEquiv.toMatrix := by
      ext x y
      have hi : (Equiv.piCongrRight (fun i => (p i).symm)) x = y ↔
          (Equiv.piCongrRight p) y = x := by
        change (Equiv.piCongrRight p).symm x = y ↔ _
        exact (Equiv.symm_apply_eq _).trans eq_comm
      simp only [conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_some_iff, hi]
      split_ifs <;> simp
    rw [e]
    exact .permutation _
  | diagonal d h =>
    have hp : (Matrix.diagonal (fun x : ∀ i, A i => ∏ i, d i (x i)))ᴴ =
        Matrix.diagonal (fun x : ∀ i, A i => ∏ i, star (d i (x i))) := by
      simp [Matrix.diagonal_conjTranspose, star_prod]
    rw [hp]
    exact GlobalStage.diagonal (address := bits) (fun i x => star (d i x)) (fun i x => by simpa using h i x)
  | walsh active =>
    have hw : SynchronizedPair.walshᴴ = SynchronizedPair.walsh := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SynchronizedPair.walsh, conjTranspose_apply]
    have hblock (i : ι) : (SynchronizedSelected.block active bits i)ᴴ =
        SynchronizedSelected.block active bits i := by
      by_cases hi : i ∈ active
      · have h : SynchronizedSelected.block active bits i =
            (blockDiagonal (fun _ : S i => SynchronizedPair.walsh)).submatrix (bits i) (bits i) := by
          ext x y
          simp [SynchronizedSelected.block, hi, blockDiagonal_apply]
        simp [h, conjTranspose_submatrix, hw]
      · simp [SynchronizedSelected.block, hi]
    rw [tensorMatrix_conjTranspose]
    simp_rw [hblock]
    exact .walsh _

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalBoxPhase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A diagonal branch of the chronological Fourier-word interpreter

The physical command reads the emitted row ticket and preserves the operand
length while operating on the packed data. Its error is measured on the
padded Fourier axes against the exact matrix specified by the same ticket.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1400000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open ShortFourier.BatchWord SynchronizedLayers.ScheduleProgram SynchronizedPadding Matrix

/-- The width-cost factor in one array multiplier sweep. -/
noncomputable def phaseClock (n : ℕ) := n * (Nat.clog 2 (addressBits n+1)+1)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact semantics of the full finite-tape box program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedLayers.ScheduleProgram
  SynchronizedPadding ResidueFourier

noncomputable section

variable {k : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
  (layout : BoxLayout b)

theorem adequate_spectators {L : ℕ} (h : BoxShape.Valid k L b)
    (j : Fin (b.length/4)) (i : Fin (count j)) :
    8 ≤ Fintype.card (Spectators (axisMod b j) (axisPad b j) i) := by
  classical
  let w := fun t : Fin b.length => (b.get t).1
  calc
    8 ≤ ∏ t ∈ Finset.univ.erase i, 2 ^ w (axis j t) :=
      spectatorFibers_ge_eight w (fun t => (h.axisBounds _ (List.get_mem b t)).1) j i
    _ = Fintype.card (Spectators (axisMod b j) (axisPad b j) i) := by
      rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun t => t ≠ i) (F := inferInstance)
        (by simp) (fun t => 2 ^ w (axis j t))]
      have shape (t : Fin (count j)) : axisMod b j t + axisPad b j t = 2 ^ w (axis j t) :=
        Nat.add_sub_of_le (h.axisBounds _ (List.get_mem b (axis j t))).2.2.2
      simp [Spectators, BlockAxis, Fintype.card_pi, shape]

theorem orientRows_member {X : Type} (dir : Bool) (rows : List X) (r : Bool × X)
    (hr : r ∈ orientRows (dir,rows)) : r.2 ∈ rows := by
  cases dir <;> simp [orientRows, polyPush] at hr <;> obtain ⟨x,h,rfl⟩ := hr <;> exact h

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterMapping
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Register-preserving map and fold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code CommonRegisters

@[simp] theorem rightBody_within {R : ℕ} {base cmd : Cmd} (hR : 3 ≤ R) :
    Within R (Task.rightBody base cmd) ↔ Within R base ∧ Within R cmd := by
  simp [Task.rightBody,Within,move,forward,forwardBody,flood,give,pack]
  grind

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating linear bank tables over a variable finite residue ring

The generator takes a modulus, an input arity and a matrix of natural numbers.
The resulting list of pairs is primitive recursive in all three arguments.
Physical letters are P192 tally trees; their entire truth table is generated from
the numerical matrix. Rectangular matrices and arity zero are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*} [Primcodable X]

noncomputable def numeral (a : ℕ) : Tree := send (tally a)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeTypes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite integer syntax of the address operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode
open IntegerMultiplication.Port

noncomputable def eraseSpot {n : ℕ} (a : Spot (Fin n)) : Bool × ℕ := (a.1,a.2.val)

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Interchange

/-- The numerical two-sided incidence table spells the given rectangles. -/
noncomputable def Represents {L T : ℕ} (bits : List Bool) (r : Fin T → Rectangle (Fin L)) : Prop :=
  ∀ (s : Bool) (t : Fin T) (v : Fin L), mask bits L T s t v = true ↔
    v ∈ (if s then (r t).destinations else (r t).sources)

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPRMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.interpret_matrixTape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive-recursive natural-number representatives of modular matrices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Raw

open Matrix KernelComputableAddress

variable {X Y : Type*} [Primcodable X] [Primcodable Y]

theorem EntryPR.mult {n : X → ℕ} {f g : X → Mat} (hn : Primrec n) (hf : EntryPR f) (hg : EntryPR g) :
    EntryPR fun x => mult (n x) (f x) (g x) :=
  primrec_rangeSum (hn.comp .fst) (Primrec.nat_mul.comp
    (hf.eval (Primrec.fst.comp .fst) (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)
    (hg.eval (Primrec.fst.comp .fst) .snd (Primrec.snd.comp (Primrec.snd.comp .fst)))).to₂

theorem EntryPR.power {n o : X → ℕ} {f : X → Mat} (hn : Primrec n) (hf : EntryPR f) (ho : Primrec o) :
    EntryPR fun x => power (n x) (f x) (o x) := by
  apply primrec_read hn
  let step (x : X) (v : ℕ × List ℕ) := write (n x) (n x) (Raw.mult (n x) (f x) (read (n x) v.2))
  have hs : Primrec₂ step := (primrec_write (hn.comp .fst) (hn.comp .fst)
    (EntryPR.mult (hn.comp .fst) (hf.pull .fst) (primrec_read (hn.comp .fst) (Primrec.snd.comp .snd)))).to₂
  refine (Primrec.nat_rec' ho (primrec_write hn hn primrec_ident) hs).of_eq fun x => ?_
  generalize o x = k
  induction k with
  | zero => rfl
  | succ k ih => simp [step, ih, powers]

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeNumericMinor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive-recursive minor verification on numerical row-major tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.NumericMinor

open NearSquareRoot.InterchangeROMRepair.Raw

variable {X : Type*} [Primcodable X]

theorem primrec_laws {p l h : X → ℕ} {A M : X → Mat} {s t : X → Picks}
    (hp : Primrec p) (hl : Primrec l) (hh : Primrec h) (hA : EntryPR A) (hM : EntryPR M)
    (hs : Primrec s) (ht : Primrec t) : PrimrecPred fun x => laws (p x) (l x) (h x) (A x) (M x) (s x) (t x) := by
  have u := (primrec_index (hs.comp .fst) .snd).to₂
  have v := (primrec_index (ht.comp .fst) .snd).to₂
  exact (primrec_picks hl hh hs).and ((primrec_picks hl hh ht).and
    ((primrec_matches hp hh hh ((primrec_entries hA u v).mult hh hM) primrec_ident).and
      (primrec_matches hp hl hl (((primrec_entries hA .right v).mult hh hM).mult hh
        (primrec_entries hA u .right)) hA)))

end Interchange.NumericMinor

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPRDecode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Row-major ground repair tables and little-endian sign masks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Raw

open KernelComputableAddress

theorem mask_bit {m : ℕ} (η : Fin m → Bool) (j : Fin m) :
    digit 2 (mask η).val j.val = (η j).toNat := by
  have h := congrArg (fun f : Fin m → Fin 2 => (f j).val)
    (finFunctionFinEquiv.symm_apply_apply (fun i => finTwoEquiv.symm (η i)))
  change digit 2 _ _ = _ at h
  rw [show digit 2 (mask η).val j.val = _ from h]
  cases h' : η j <;> rfl

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPR
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A primitive recursive checker for the complete repair matrix tape

All dimensions, the modulus, the mask, the power and the matrix tape are
inputs to the same natural-number algorithm. Matrix equality is checked
entry by entry modulo the supplied positive modulus.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Raw

open KernelComputableAddress Matrix

noncomputable def signDigit (p z j : ℕ) : ℕ := if digit 2 z j = 0 then 1 else p

noncomputable def signTotal (p z m : ℕ) : ℕ := ∏ j ∈ Finset.range m, signDigit p z j

noncomputable def pencilMat (p w m : ℕ) (t : Tape) (z : ℕ) : Mat :=
  add (atSlot t 0 w) (fun i j => ∑ k ∈ Finset.range m,
    signDigit p z k * atSlot t (1+k) w i j)

/-- The ground-ring response evaluated using natural representatives. -/
noncomputable def responseMat (p w s m o half : ℕ) (t : Tape) (z : ℕ) : Mat :=
  let P := power w (pencilMat p w m t z) o
  let H := atSlot t (1+m) w
  let G := atSlot t (2+m) s
  let K u v := atSlot t (correctionSlot m z u v) s
  let T u := add (mult s (K u false) (mult w H P)) (mult s (K u true) H)
  add (sub p (sub p P (scale half (sub p (mult w P (mult w P P)) P))) (mult w P (mult s G (T false))))
    (mult s G (T true))

noncomputable def Valid (p w s m o half : ℕ) (t : Tape) : Prop :=
  ∀ z < 2^m, equalMod p w w (responseMat p w s m o half t z) (scale (signTotal p z m) ident)

noncomputable instance instDecidableValid (p w s m o half : ℕ) (t : Tape) : Decidable (Valid p w s m o half t) :=
  inferInstanceAs (Decidable (∀ z < 2^m, equalMod p w w _ _))

variable {X : Type*} [Primcodable X]

theorem primrec_signDigit {p z j : X → ℕ} (hp : Primrec p) (hz : Primrec z) (hj : Primrec j) :
    Primrec fun x => signDigit (p x) (z x) (j x) :=
  Primrec.ite (Primrec.eq.comp (primrec_digit (.const 2) hz hj) (.const 0)) (.const 1) hp

theorem primrec_signTotal {p z m : X → ℕ} (hp : Primrec p) (hz : Primrec z) (hm : Primrec m) :
    Primrec fun x => signTotal (p x) (z x) (m x) := by
  let step (x : X) (v : ℕ × ℕ) := v.2 * signDigit (p x) (z x) v.1
  have hs : Primrec₂ step := (Primrec.nat_mul.comp (Primrec.snd.comp .snd)
    (primrec_signDigit (hp.comp .fst) (hz.comp .fst) (Primrec.fst.comp .snd))).to₂
  refine (Primrec.nat_rec' hm (.const 1) hs).of_eq fun x => ?_
  unfold signTotal
  generalize m x = n
  induction n with
  | zero => simp
  | succ n ih => simp [step, ih, Finset.prod_range_succ]

theorem primrec_pencilMat {p w m z : X → ℕ} {t : X → Tape}
    (hp : Primrec p) (hw : Primrec w) (hm : Primrec m) (hz : Primrec z) (ht : Primrec t) :
    EntryPR fun x => pencilMat (p x) (w x) (m x) (t x) (z x) := by
  apply EntryPR.add (primrec_atSlot ht (.const 0) hw)
  apply primrec_rangeSum (hm.comp .fst)
  unfold Primrec₂
  apply Primrec.nat_mul.comp
  · exact primrec_signDigit (hp.comp (Primrec.fst.comp .fst)) (hz.comp (Primrec.fst.comp .fst)) .snd
  · exact (primrec_atSlot (ht.comp (Primrec.fst.comp .fst))
      (Primrec.nat_add.comp (.const 1) .snd) (hw.comp (Primrec.fst.comp .fst))).eval
      .id (Primrec.fst.comp (Primrec.snd.comp .fst)) (Primrec.snd.comp (Primrec.snd.comp .fst))

/-- Uniform numerical matrix response, including the input order of the pencil power. -/
theorem primrec_responseMat {p w s m o half z : X → ℕ} {t : X → Tape}
    (hp : Primrec p) (hw : Primrec w) (hs : Primrec s) (hm : Primrec m) (ho : Primrec o)
    (hh : Primrec half) (ht : Primrec t) (hz : Primrec z) :
    EntryPR fun x => responseMat (p x) (w x) (s x) (m x) (o x) (half x) (t x) (z x) := by
  let P := EntryPR.power hw (primrec_pencilMat hp hw hm hz ht) ho
  let H := primrec_atSlot ht (Primrec.nat_add.comp (.const 1) hm) hw
  let G := primrec_atSlot ht (Primrec.nat_add.comp (.const 2) hm) hs
  have K (u v : Bool) : EntryPR fun x => atSlot (t x) (correctionSlot (m x) (z x) u v) (s x) :=
    primrec_atSlot ht (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (.const 3) hm) (Primrec.nat_mul.comp (.const 4) hz))
      (.const (2*u.toNat))) (.const v.toNat)) hs
  let T (u : Bool) := (EntryPR.mult hs (K u false) (EntryPR.mult hw H P)).add (EntryPR.mult hs (K u true) H)
  exact (EntryPR.sub hp (EntryPR.sub hp P (EntryPR.scale hh (EntryPR.sub hp (EntryPR.mult hw P (EntryPR.mult hw P P)) P)))
    (EntryPR.mult hw P (EntryPR.mult hs G (T false)))).add (EntryPR.mult hs G (T true))

theorem primrec_valid {p w s m o half : X → ℕ} {t : X → Tape}
    (hp : Primrec p) (hw : Primrec w) (hs : Primrec s) (hm : Primrec m) (ho : Primrec o)
    (hh : Primrec half) (ht : Primrec t) :
    PrimrecPred fun x => Valid (p x) (w x) (s x) (m x) (o x) (half x) (t x) := by
  apply bounded (primrec_pow (.const 2) hm)
  apply primrec_matches (hp.comp .fst) (hw.comp .fst) (hw.comp .fst)
  · exact primrec_responseMat (hp.comp .fst) (hw.comp .fst) (hs.comp .fst) (hm.comp .fst)
      (ho.comp .fst) (hh.comp .fst) (ht.comp .fst) .snd
  · exact EntryPR.scale (primrec_signTotal (hp.comp .fst) .snd (hm.comp .fst)) primrec_ident

theorem cast_signDigit (p : ℕ) {m : ℕ} (η : Fin m → Bool) (j : Fin m) :
    (signDigit p (mask η).val j.val : ZMod (p+1)) = charSign (η j) := by
  have h : (p : ZMod (p+1)) + 1 = 0 := by
    simpa only [Nat.cast_succ] using ZMod.natCast_self (p+1)
  rw [signDigit, mask_bit]
  cases hj : η j <;> simp [charSign, eq_neg_of_add_eq_zero_left h]

theorem cast_signTotal (p : ℕ) {m : ℕ} (η : Fin m → Bool) :
    (signTotal p (mask η).val m : ZMod (p+1)) = signProduct η := by
  rw [signTotal, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ => cast_signDigit p η j

theorem interpret_pencilMat (p w s m : ℕ) (t : Tape) (η : Fin m → Bool) :
    interpret p w w (pencilMat p w m t (mask η).val) = onSign (decode p w s m t) η := by
  ext i j
  simp only [pencilMat, interpret, add, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, onSign,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [cast_signDigit]
  rfl

theorem interpret_responseMat (p w s m o half : ℕ) (t : Tape) (η : Fin m → Bool) :
    interpret p w w (responseMat p w s m o half t (mask η).val) =
      response (decode p w s m t) η o (half : ZMod (p+1)) := by
  simp only [responseMat, interpret_add, interpret_sub, interpret_scale,
    interpret_mult, interpret_power, interpret_pencilMat p w s m, response, correctionSlot, decode]

/-- The primitive recursive entry tests decide exactly the full abstract acceptance predicate. -/
theorem valid_iff (p w s m o half : ℕ) (t : Tape) :
    Valid p w s m o half t ↔ accepts (decode p w s m t) o (half : ZMod (p+1)) = true := by
  rw [accepts_iff]
  constructor
  · intro h η
    have H := (matches_iff ..).mp (h (mask η).val (mask η).isLt)
    simpa only [interpret_responseMat, interpret_scale, cast_signTotal, interpret_ident] using H
  · intro h z hz
    obtain ⟨η, hη⟩ := mask_surjective m (⟨z, hz⟩ : Fin (2^m))
    obtain rfl : z = (mask η).val := (congrArg Fin.val hη).symm
    apply (matches_iff ..).mpr
    simpa only [interpret_responseMat, interpret_scale, cast_signTotal, interpret_ident] using h η

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairFinite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Testing a repair table on the binary address alphabet

Each frequency in an arbitrary ordered address alphabet has a sign pattern
already realized over `Fin 2`. Its row transfer can be tested independently
because the swap spectrum is an equivalence.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace SwapRepair.ROMCheck

open OAI.LinearAlgebra.FiniteFourier SwapSpectrum Matrix
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (inverse_two)
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (digit_sign)
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (spectrum_swapAll)
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (mix_spectral)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The diagonal entries of the predictor at one sign pattern. -/
noncomputable def predictor (e : Environment R m) (k : Pattern m) : Fin (width m) → Coeff R m :=
  countPredictorEigenvalue (B := (order m) ^ clock m) e.root k

/-- The entire Hermite transfer on a single sign pattern. -/
noncomputable def scalar (e : Environment R m) (T : Table R m) (k : Pattern m)
    (v : Fin (width m) → Coeff R m) (i : Fin (width m)) : Coeff R m :=
  let p := predictor e k
  let H := repairCheck e.nodes (checks m)
  let t := T k (H *ᵥ (p * v), H *ᵥ v)
  (p i - e.invRadix * (p i ^ 3 - p i)) * v i -
    p i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i

/-- Pointwise scalar condition independent of the address alphabet. -/
noncomputable def ScalarCorrect (e : Environment R m) (T : Table R m) : Prop :=
  ∀ k v i, scalar e T k v i = countQueryProduct e.root k * v i

/-- The physical row permutation identity for one ordered alphabet. -/
noncomputable def CorrectOn (e : Environment R m) (T : Table R m) (C : Type*) [LinearOrder C] : Prop :=
  ∀ (x : Fin (width m) → Row (Fin m) C (Coeff R m)) i a,
    run e T x i a = x i (swapAll a)

noncomputable abbrev transform (e : Environment R m) (C : Type*) [LinearOrder C] :=
  spectrum (List.finRange m) e.invRadix (inverse_two e) (C := C)

/-- The fitted table and the taped program share a scalar evaluator even for
tables which fail the repair identity. -/
theorem run_spectrum {C : Type*} [LinearOrder C] (e : Environment R m) (T : Table R m)
    (x : Fin (width m) → Row (Fin m) C (Coeff R m)) (i : Fin (width m)) (a : Address (Fin m) C) :
    transform e C (run e T x i) a =
      scalar e T (pattern a) (fun j => transform e C (x j) a) i := by
  let S := transform e C
  let k := pattern (C := C) (m := m)
  let Q (j : Fin m) := LinearMap.funLeft (Coeff R m) (Coeff R m) (swap (C := C) j)
  have hQ (j : Fin m) (f : Row (Fin m) C (Coeff R m)) (ω : Address (Fin m) C) :
      S (Q j f) ω = digitPhase e.root (k ω j) * S f ω := by
    rw [digit_sign e]
    exact congrFun (spectrum_diagonal (List.finRange m) e.invRadix (inverse_two e)
      (List.nodup_finRange m) (List.mem_finRange j) f) ω
  have hP (y : Fin (width m) → Row (Fin m) C (Coeff R m)) (r : Fin (width m)) (ω : Address (Fin m) C) :
      S ((stage e)^[order m] y r) ω = predictor e (k ω) r * S (y r) ω := by
    change S ((queryPencilStage Q e.pencil.A₀ e.pencil.A)^[order m] y r) ω = _
    rw [queryPencilStage_eq_countPencilStep Q e.pencil.A₀ e.pencil.A e.root S k hQ e.pencil.L e.pencil.stage]
    exact countPencilStep_iterate_predictor e.root S k e.pencil.L e.pencil.power y r ω
  exact HermiteScalar e.invRadix S (repairCheck e.nodes (checks m)) (predictor e ∘ k)
    (T ∘ k) ((stage e)^[order m]) hP x i a

theorem scalar_of_binary (e : Environment R m) (T : Table R m)
    (h : CorrectOn e T (Fin 2)) : ScalarCorrect e T := by
  intro k v i
  let S := transform e (Fin 2)
  let x (r : Fin (width m)) := S.symm (fun _ => v r)
  let a := binaryAddress k
  have hx (r : Fin (width m)) : S (x r) a = v r := by simp [x]
  have heq : run e T x i = fun u => x i (swapAll u) := funext (h x i)
  have h₁ := run_spectrum e T x i a
  change S (run e T x i) a = scalar e T (pattern a) (fun j => S (x j) a) i at h₁
  rw [heq] at h₁
  have h₂ := spectrum_swapAll e (x i) a
  change S (fun u => x i (swapAll u)) a = countQueryProduct e.root (pattern a) * S (x i) a at h₂
  simpa only [a, pattern_binaryAddress, hx] using h₁.symm.trans h₂

/-- Linear map whose entries are precisely the row tests at a given sign pattern. -/
noncomputable def scalarMap (e : Environment R m) (T : Table R m) (k : Pattern m) :
    (Fin (width m) → Coeff R m) →ₗ[Coeff R m] (Fin (width m) → Coeff R m) :=
  let p := predictor e k
  let H := repairCheck e.nodes (checks m)
  let block := T k ∘ₗ ((H.mulVecLin ∘ₗ scaleRows p).prod H.mulVecLin)
  let G := Hᵀ.mulVecLin
  scaleRows (fun i => p i - e.invRadix * (p i ^ 3 - p i)) -
    scaleRows p ∘ₗ G ∘ₗ LinearMap.fst _ _ _ ∘ₗ block + G ∘ₗ LinearMap.snd _ _ _ ∘ₗ block

@[simp] theorem scalarMap_apply (e : Environment R m) (T : Table R m) (k : Pattern m)
    (v : Fin (width m) → Coeff R m) (i : Fin (width m)) : scalarMap e T k v i = scalar e T k v i := rfl

end SwapRepair.ROMCheck

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairLower
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.SwapRepair.ROMCheck.scalarMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ground-field matrix coordinates for the binary repair pencil -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace InterchangeROMRepair.Lower

open OAI.LinearAlgebra.FiniteFourier Matrix SwapRepair
open NearSquareRoot.Interchange.PackedPencil (ClockPos rowIndex)

variable {K I J : Type} [Field K] {m : ℕ}

/-- Expand a vector of extension rows using the fixed power basis. -/
noncomputable def flatten (x : I → Coeff K m) : I × BasisIndex m → K :=
  fun q => components K m (x q.1) q.2

noncomputable def unflatten (x : I × BasisIndex m → K) : I → Coeff K m :=
  fun i => (components K m).symm (fun d => x (i,d))

@[simp] theorem flatten_unflatten (x : I × BasisIndex m → K) : flatten (unflatten x) = x := by
  funext ⟨i,d⟩
  simp [flatten,unflatten]

@[simp] theorem unflatten_flatten (x : I → Coeff K m) : unflatten (flatten x) = x := by
  funext i
  simp [flatten,unflatten]

noncomputable def flatEquiv (K I : Type) [Field K] (m : ℕ) :
    (I → Coeff K m) ≃ₗ[K] (I × BasisIndex m → K) where
  toFun := flatten
  invFun := unflatten
  left_inv := unflatten_flatten
  right_inv := flatten_unflatten
  map_add' x y := by ext ⟨i,d⟩; simp [flatten]
  map_smul' c x := by ext ⟨i,d⟩; simp [flatten]

noncomputable def flatMap [Fintype I] [DecidableEq I] (f : (I → Coeff K m) →ₗ[Coeff K m] (J → Coeff K m)) :
    Matrix (J × BasisIndex m) (I × BasisIndex m) K :=
  LinearMap.toMatrix' ((flatEquiv K J m).toLinearMap ∘ₗ
    ((f.restrictScalars K) ∘ₗ (flatEquiv K I m).symm.toLinearMap))

@[simp] theorem flatMap_mulVec [Fintype I] [DecidableEq I]
    (f : (I → Coeff K m) →ₗ[Coeff K m] (J → Coeff K m)) (x : I → Coeff K m) :
    flatMap f *ᵥ flatten x = flatten (f x) := by
  rw [flatMap,LinearMap.toMatrix'_mulVec]
  change flatten (f (unflatten (flatten x))) = _
  rw [unflatten_flatten]

/-- The check and synthesis operators have independent base-field matrices. -/
noncomputable def flattenMatrix [Fintype I] [DecidableEq I] (A : Matrix J I (Coeff K m)) :
    Matrix (J × BasisIndex m) (I × BasisIndex m) K := flatMap A.mulVecLin

@[simp] theorem flattenMatrix_mulVec [Fintype I] [DecidableEq I] (A : Matrix J I (Coeff K m))
    (x : I → Coeff K m) : flattenMatrix A *ᵥ flatten x = flatten (A *ᵥ x) :=
  flatMap_mulVec A.mulVecLin _

/-- The four blocks of the sign-pattern table, with false denoting the first input or output. -/
noncomputable def tableBlock (T : Table K m) (η : Pattern m) (out input : Bool) :
    (Fin (checks m) → Coeff K m) →ₗ[Coeff K m] (Fin (checks m) → Coeff K m) :=
  let E := Coeff K m
  let V := Fin (checks m) → E
  let embed := if input then LinearMap.inr E V V else LinearMap.inl E V V
  let project := if out then LinearMap.snd E V V else LinearMap.fst E V V
  project ∘ₗ ((T η) ∘ₗ embed)

noncomputable def tableMatrix (T : Table K m) (η : Pattern m) (out input : Bool) :=
  flatMap (tableBlock T η out input)

theorem tableMatrix_mulVec (T : Table K m) (η : Pattern m) (out : Bool)
    (x y : Fin (checks m) → Coeff K m) :
    tableMatrix T η out false *ᵥ flatten x + tableMatrix T η out true *ᵥ flatten y =
      flatten (if out then (T η (x,y)).2 else (T η (x,y)).1) := by
  have h : T η (x,y) = T η (x,0) + T η (0,y) := by
    rw [← map_add]; simp
  rw [h]
  cases out <;> simp only [tableMatrix,flatMap_mulVec,tableBlock,Bool.false_eq_true,
    ite_false, if_false,ite_true, if_true,LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,
    LinearMap.fst_apply,LinearMap.snd_apply,Prod.fst_add,Prod.snd_add] <;>
    exact ((flatEquiv K (Fin (checks m)) m).map_add _ _).symm

/-- A matrix with one row block for each shift; inactive inter-block entries vanish. -/
noncomputable def blockMatrix (A : Pattern m → Matrix (ClockPos m) (ClockPos m) (Coeff K m)) :
    Matrix (Fin (width m)) (Fin (width m)) (Coeff K m) :=
  fun i j =>
    let u := (rowEquiv m).symm i
    let v := (rowEquiv m).symm j
    if u.1 = v.1 then A u.1 u.2 v.2 else 0

theorem blockMatrix_mulVec (A : Pattern m → Matrix (ClockPos m) (ClockPos m) (Coeff K m))
    (β : Pattern m) (u : ClockPos m) (x : Fin (width m) → Coeff K m) :
    (blockMatrix A *ᵥ x) (rowEquiv m (β,u)) =
      (A β *ᵥ fun v => x (rowEquiv m (β,v))) u := by
  classical
  change (∑ j : Fin (width m), blockMatrix A (rowEquiv m (β,u)) j * x j) =
    ∑ v : ClockPos m, A β u v * x (rowEquiv m (β,v))
  rw [← Equiv.sum_comp (rowEquiv m) (fun j : Fin (width m) => blockMatrix A (rowEquiv m (β,u)) j * x j)]
  simp [blockMatrix, Fintype.sum_prod_type, ite_mul]

noncomputable def mixerMatrix (A : Pattern m → Matrix (ClockPos m) (ClockPos m) (Coeff K m)) :=
  flattenMatrix (blockMatrix A)

theorem blockMatrix_pow_mulVec (A : Pattern m → Matrix (ClockPos m) (ClockPos m) (Coeff K m))
    (β : Pattern m) (x : Fin (width m) → Coeff K m) (n : ℕ) :
    (fun v => (blockMatrix A ^ n *ᵥ x) (rowEquiv m (β,v))) =
      A β ^ n *ᵥ (fun v => x (rowEquiv m (β,v))) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,← ih]
    exact funext (fun v => blockMatrix_mulVec A β v _)

@[simp] theorem flattenMatrix_pow_mulVec [Fintype I] [DecidableEq I] (A : Matrix I I (Coeff K m))
    (n : ℕ) (x : I → Coeff K m) :
    flattenMatrix A ^ n *ᵥ flatten x = flatten (A ^ n *ᵥ x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,ih,flattenMatrix_mulVec]

theorem flatten_add (x y : I → Coeff K m) : flatten (x+y) = flatten x + flatten y :=
  (flatEquiv K I m).map_add _ _

theorem flatten_sub (x y : I → Coeff K m) : flatten (x-y) = flatten x - flatten y :=
  map_sub (flatEquiv K I m) _ _

theorem flatten_smul (a : K) (x : I → Coeff K m) : flatten (a • x) = a • flatten x :=
  (flatEquiv K I m).map_smul _ _

theorem flatten_sum {N : Type} [Fintype N] (x : N → I → Coeff K m) :
    flatten (∑ i, x i) = ∑ i, flatten (x i) :=
  map_sum (flatEquiv K I m) x _

noncomputable def evaluated (e : Environment K m) (η : Fin m → Bool) (β : Pattern m) :
    Matrix (ClockPos m) (ClockPos m) (Coeff K m) :=
  (e.pencil.L β).map (MvPolynomial.eval (queryPowerValues e.root (signPattern η)))

theorem evaluated_eq (e : Environment K m) (η : Fin m → Bool) (β : Pattern m) :
    evaluated e η β = e.pencil.A₀ β +
      ∑ j, (if η j then (-1 : K) else 1) • e.pencil.A β j 1 := by
  classical
  have hn : (Finset.univ : Finset (ZMod 2)).erase 0 = {1} := by decide
  rw [evaluated,e.pencil.stage]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hn,Finset.sum_singleton]
  cases h : η j <;> simp [queryPowerValues, signPattern, h, digitPhase_apply, ZMod.val_one_eq_one_mod]

/-- The ordinary stored constant and query matrices specialize to precisely the
matrix of the polynomial pencil over the extension. -/
theorem signed_eq (e : Environment K m) (η : Fin m → Bool) :
    mixerMatrix e.pencil.A₀ + (∑ j, (if η j then (-1 : K) else 1) •
      mixerMatrix (fun β => e.pencil.A β j 1)) = mixerMatrix (evaluated e η) := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨x,rfl⟩ := (flatEquiv K (Fin (width m)) m).surjective v
  change _ *ᵥ flatten x = _ *ᵥ flatten x
  simp only [add_mulVec,sum_mulVec,smul_mulVec,mixerMatrix,flattenMatrix_mulVec,
    ← flatten_smul,← flatten_sum,← flatten_add]
  apply congrArg flatten
  funext i
  obtain ⟨⟨β,u⟩,rfl⟩ := (rowEquiv m).surjective i
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,blockMatrix_mulVec,evaluated_eq,
    add_mulVec,sum_mulVec,smul_mulVec]

noncomputable def predictor (e : Environment K m) (η : Fin m → Bool) (i : Fin (width m)) : Coeff K m :=
  countPredictorEigenvalue (B := order m ^ clock m) e.root (signPattern η) i

set_option maxHeartbeats 1500000 in
theorem evaluated_pow_mulVec (e : Environment K m) (η : Fin m → Bool) (x : Fin (width m) → Coeff K m) :
    mixerMatrix (evaluated e η) ^ order m *ᵥ flatten x = flatten (predictor e η * x) := by
  rw [mixerMatrix,flattenMatrix_pow_mulVec]
  apply congrArg flatten
  funext i
  obtain ⟨⟨β,u⟩,rfl⟩ := (rowEquiv m).surjective i
  have h := congrFun (blockMatrix_pow_mulVec (evaluated e η) β x (order m)) u
  rw [evaluated,specialize_matrix_root _ (e.pencil.power β),smul_mulVec,one_mulVec] at h
  have hidx : ((shiftRowEquivFin 2 m (order m ^ clock m)).symm (rowEquiv m (β,u))).1 = β := by
    let c : ClockPos m ≃ Fin (order m ^ clock m) := Fintype.equivFinOfCardEq (by simp [ClockPos])
    exact congrArg Prod.fst ((shiftRowEquivFin 2 m (order m ^ clock m)).symm_apply_apply (β,c u))
  simpa only [predictor,countPredictorEigenvalue,hidx,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] using h

end InterchangeROMRepair.Lower

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairLowerWitness
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A witness for the executable binary pencil certificate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace InterchangeROMRepair.Lower

open OAI.LinearAlgebra.FiniteFourier Matrix SwapRepair

variable {K : Type} [Field K] {m : ℕ}

noncomputable abbrev RowIndex (m : ℕ) := Fin (width m) × BasisIndex m
noncomputable abbrev CheckIndex (m : ℕ) := Fin (checks m) × BasisIndex m

/-- Store both pencil terms and both Hermite check directions in base-field coordinates. -/
noncomputable def frozen (e : Environment K m) (T : Table K m) : Spec K (RowIndex m) (CheckIndex m) m where
  base := mixerMatrix e.pencil.A₀
  term j := mixerMatrix (fun β => e.pencil.A β j 1)
  extract := flattenMatrix (repairCheck e.nodes (checks m))
  restore := flattenMatrix (repairCheck e.nodes (checks m))ᵀ
  correct η := tableMatrix T (signPattern η)

theorem frozen_pow_mulVec (e : Environment K m) (T : Table K m) (η : Fin m → Bool)
    (x : Fin (width m) → Coeff K m) :
    onSign (frozen e T) η ^ order m *ᵥ flatten x = flatten (predictor e η * x) := by
  change (mixerMatrix e.pencil.A₀ + ∑ j, (if η j then (-1 : K) else 1) •
    mixerMatrix (fun β => e.pencil.A β j 1)) ^ order m *ᵥ flatten x = _
  rw [signed_eq, evaluated_pow_mulVec]

/-- Every candidate auxiliary table gives exactly its mathematical scalar transfer,
including candidates that do not implement a correct repair. -/
theorem frozen_runSign (e : Environment K m) (T : Table K m) (η : Fin m → Bool)
    (half : K) (hh : 2 * half = 1) (x : Fin (width m) → Coeff K m) :
    runSign (frozen e T) η (order m) half (flatten x) =
      flatten (ROMCheck.scalar e T (signPattern η) x) := by
  have inv := InterchangeSpectralComponents.invRadix_eq e half hh
  let H := repairCheck e.nodes (checks m)
  let k := signPattern η
  let p := predictor e η
  have hext (x : Fin (width m) → Coeff K m) : (frozen e T).extract *ᵥ flatten x = flatten (H *ᵥ x) :=
    flattenMatrix_mulVec _ _
  have hrest (y : Fin (checks m) → Coeff K m) : (frozen e T).restore *ᵥ flatten y = flatten (Hᵀ *ᵥ y) :=
    flattenMatrix_mulVec _ _
  have hcorr (b : Bool) (x y : Fin (checks m) → Coeff K m) :
      (frozen e T).correct η b false *ᵥ flatten x + (frozen e T).correct η b true *ᵥ flatten y =
        flatten (if b then (T k (x,y)).2 else (T k (x,y)).1) :=
    tableMatrix_mulVec T k b x y
  simp only [runSign,frozen_pow_mulVec,hext,hrest,hcorr,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,
    ← flatten_sub,← flatten_smul,← flatten_add]
  apply congrArg flatten
  funext i
  change p i * x i - half • (p i * (p i * (p i * x i)) - p i * x i) -
    p i * (Hᵀ *ᵥ (T k (H *ᵥ (p*x),H *ᵥ x)).1) i +
    (Hᵀ *ᵥ (T k (H *ᵥ (p*x),H *ᵥ x)).2) i =
    (p i - e.invRadix * (p i ^ 3 - p i)) * x i -
    p i * (Hᵀ *ᵥ (T k (H *ᵥ (p*x),H *ᵥ x)).1) i +
    (Hᵀ *ᵥ (T k (H *ᵥ (p*x),H *ᵥ x)).2) i
  rw [Algebra.smul_def,inv]
  ring

theorem queryProduct_eq (e : Environment K m) (η : Fin m → Bool) :
    countQueryProduct e.root (signPattern η) = algebraMap K (Coeff K m) (signProduct η : K) := by
  rw [countQueryProduct,signProduct,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  cases h : η j <;> simp [digitPhase_apply,signPattern,h,charSign,ZMod.val_one_eq_one_mod]

/-- Freezing an arbitrary table preserves the complete finite test against physical repair. -/
theorem accepts_of_scalar [DecidableEq K] (e : Environment K m) (T : Table K m)
    (h : ROMCheck.ScalarCorrect e T) (half : K) (hh : 2 * half = 1) :
    accepts (frozen e T) (order m) half = true := by
  rw [accepts_iff_rows]
  intro η y
  obtain ⟨x,rfl⟩ := (flatEquiv K (Fin (width m)) m).surjective y
  change runSign _ _ _ _ (flatten x) = _ • flatten x
  rw [frozen_runSign _ _ _ _ hh,← flatten_smul]
  apply congrArg flatten
  funext i
  rw [h,queryProduct_eq e η]
  rw [Pi.smul_apply,Algebra.smul_def]

/-- The executable finite matrix search has a witness with the prescribed dimensions
and pencil order, for every odd-characteristic ground field and every legal parameter. -/
theorem exists_accepted [DecidableEq K] (hm : 2 ≤ m) (half : K) (hh : 2 * half = 1) :
    ∃ t : Spec K (RowIndex m) (CheckIndex m) m, accepts t (order m) half = true := by
  obtain ⟨e⟩ := exists_environment K (isUnit_iff_exists_inv.mpr ⟨half,hh⟩) m
  obtain ⟨T,hT⟩ := exists_table hm e
  exact ⟨frozen e T,accepts_of_scalar e T (ROMCheck.scalar_of_binary e T (hT (Fin 2))) _ hh⟩

end InterchangeROMRepair.Lower

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairLowerSizes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer sizes of the binary repair tables

The two rounded endpoints of the real interpolation window contribute twice its
radius and one parity bit. This gives the exact source dimensions through
primitive recursive arithmetic, including the size of the coefficient basis.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sizes

open OAI.LinearAlgebra.FiniteFourier SwapRepair KernelComputableAddress

theorem rows_eq (m : ℕ) : rows m = width m := by
  simp [rows,clockDigits_eq,pencilOrder_eq,width,primePredictorRows,clock]

theorem checkRows_eq (m : ℕ) : checkRows m = checks m := by
  simp [checkRows,rows_eq,checks,countRepairChecks,width,primePredictorRows,clock]

theorem basisCount_eq (m : ℕ) : basisCount m = 2 ^ primeRepairExtensionExponent 2 m := by
  simp [basisCount,primeRepairExtensionExponent,windowDegree_eq,rows_eq,width]

/-- A primitive recursion for the ceiling logarithm increments at powers of two. -/
theorem primrec_clog2 : Primrec (Nat.clog 2) := by
  let step (n k : ℕ) := if 2^k = n then k+1 else k
  have hs : Primrec₂ step := (Primrec.ite
    (Primrec.eq.comp (primrec_pow (Primrec.const 2) Primrec.snd) Primrec.fst)
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) Primrec.snd).to₂
  apply (Primrec.nat_rec₁ 0 hs).of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ih,step]
    split_ifs with h
    · have lower := (Nat.clog_lt_clog_succ_iff (by decide : 1 < 2)).2 h
      have upper : Nat.clog 2 (n+1) ≤ Nat.clog 2 n + 1 := by
        apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
        rw [pow_succ,h]
        have pos : 0 < n := h ▸ Nat.two_pow_pos _
        omega
      omega
    · exact (Nat.clog_eq_clog_succ_iff (by decide : 1 < 2)).2 h

theorem primrec_windowRadius : Primrec windowRadius :=
  let twice := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  primrec_sqrtUp.comp (Primrec.nat_mul.comp twice (primrec_clog2.comp twice))

theorem primrec_windowDegree : Primrec windowDegree :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_windowRadius)
    (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))

theorem primrec_pencilOrder : Primrec pencilOrder :=
  primrec_pow (Primrec.const 2) (primrec_clog2.comp (Primrec.nat_max.comp (Primrec.const 2) primrec_windowDegree))

theorem primrec_clockDigits : Primrec clockDigits :=
  primrec_pow (Primrec.nat_add.comp primrec_pencilOrder (Primrec.const 1))
    (Primrec.nat_mul.comp Primrec.id (Primrec.const 2))

theorem primrec_rows : Primrec rows :=
  Primrec.nat_mul.comp (primrec_pow (Primrec.const 2) Primrec.id)
    (primrec_pow primrec_pencilOrder primrec_clockDigits)

theorem primrec_checkRows : Primrec checkRows :=
  Primrec.nat_div.comp primrec_rows (Primrec.nat_mul.comp (Primrec.const 2) (primrec_pow Primrec.id (Primrec.const 3)))

theorem primrec_basisCount : Primrec basisCount :=
  primrec_pow (Primrec.const 2) (Primrec.nat_max.comp
    (primrec_clog2.comp (Primrec.nat_max.comp (Primrec.const 2) primrec_windowDegree)) (primrec_clog2.comp primrec_rows))

/-- A candidate of computably specified shape exists for every template parameter. -/
theorem exists_accepted {K : Type} [Field K] [DecidableEq K] {m : ℕ} (hm : 2 ≤ m)
    (half : K) (hh : 2 * half = 1) :
    ∃ t : Spec K (Fin (rows m) × Fin (basisCount m)) (Fin (checkRows m) × Fin (basisCount m)) m,
      accepts t (pencilOrder m) half = true := by
  let valid (w s a b : ℕ) := ∃ t : Spec K (Fin w × Fin a) (Fin s × Fin a) m,
    accepts t b half = true
  change valid (rows m) (checkRows m) (basisCount m) (pencilOrder m)
  rw [rows_eq,checkRows_eq,basisCount_eq,pencilOrder_eq]
  exact Lower.exists_accepted hm half hh

end InterchangeROMRepair.Sizes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-dimensional serial row and check indices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair

open Matrix

variable {R I J I' J' : Type} {m : ℕ} [CommRing R]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype J']

/-- A family of valid ROMs on contiguous row indices with computable integer dimensions. -/
theorem exists_fin_accepted {K : Type} [Field K] [DecidableEq K] {m : ℕ} (hm : 2 ≤ m)
    (half : K) (hh : 2 * half = 1) :
    ∃ t : Spec K (Fin (Sizes.rows m * Sizes.basisCount m))
        (Fin (Sizes.checkRows m * Sizes.basisCount m)) m,
      accepts t (Sizes.pencilOrder m) half = true := by
  obtain ⟨t,ht⟩ := Sizes.exists_accepted hm half hh
  exact ⟨_, accepts_reindex t finProdFinEquiv.symm finProdFinEquiv.symm _ _ ht⟩

end InterchangeROMRepair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairCompiler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective selection of all ground coefficients in a binary interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Raw

open Sizes

theorem primrec_rowCount : Primrec rowCount := Primrec.nat_mul.comp primrec_rows primrec_basisCount

theorem primrec_checkCount : Primrec checkCount := Primrec.nat_mul.comp primrec_checkRows primrec_basisCount

/-- A finite ground tape of the prescribed computable size exists for every legal parameter. -/
theorem exists_valid {p m : ℕ} (prime : (p+1).Prime) (odd : 2 < p+1) (hm : 2 ≤ m) :
    ∃ t, Valid p (rowCount m) (checkCount m) m (pencilOrder m) (halfCode p) t := by
  let : Fact (p+1).Prime := ⟨prime⟩
  obtain ⟨t,ht⟩ := exists_fin_accepted hm (halfCode p : ZMod (p+1)) (halfCode_spec prime odd)
  exact ⟨encode t, (valid_iff ..).mpr (by simpa [rowCount,checkCount] using ht)⟩

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer contraction tests for interchange templates

The selected minor and the incidence list determine the maximum number of
recursive calls for one batch. Integer exponentiation checks its normalized
cost at the rational exponent chosen by the schedule generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateCost

open OAI.LinearAlgebra.FiniteFourier InterchangeROMRepair.Sizes Generator

/-- Integer test for the padded batch and the two reserve passes. -/
noncomputable def accept (j m a b W C : ℕ) : Bool :=
  contractionTest (C*BatchRows.groups b W + 2*a*b) b m (j+4) (2*(j+2))

theorem width_eq (m L : ℕ) : width m L = independentRows m * L := by
  simp only [width,rows_eq,basisCount_eq,independentRows,componentWidth,SwapRepair.BasisIndex,Fintype.card_fin]

theorem calls_eq (p k m : ℕ) [Fact p.Prime] :
    calls m (hammingReserve p k) (Fintype.card (HammingLabels p k)) (hammingLabelMatrix p (2^k)).rank
      (labelIncidence p k (Fact.out : p.Prime).pos) = batchCalls p k m 108 := by
  simp only [calls,batchCalls,card_gramIndex,hammingReserve,HammingLabels,pencilOrder_eq,rows_eq,
    checkRows_eq,basisCount_eq,independentRows,correctedRows,componentWidth,SwapRepair.BasisIndex,Fintype.card_fin]
  ring

theorem accept_iff (j m a b W C : ℕ) (hb : 0 < b) :
    accept j m a b W C = true ↔
      ((C * BatchRows.groups b W : ℕ) : ℝ)/b + 2*a < (m : ℝ)^(targetExponent j) := by
  have he : ((j+4 : ℕ) : ℝ) / (2*(j+2) : ℕ) = targetExponent j := by
    unfold targetExponent
    push_cast
    field_simp
    ring
  rw [accept, contractionTest_correct _ _ _ _ _ hb (by positivity), he]
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ (by exact_mod_cast hb.ne')]

open StageRoute StageLedger IntegerMultiplication.Port

variable {X : Type*} [Primcodable X]

theorem primrec_width {m L : X → ℕ} (hm : Primrec m) (hL : Primrec L) :
    Primrec fun x => width (m x) (L x) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_rows.comp hm) (primrec_basisCount.comp hm)) hL

theorem primrec_calls {m a L h inc : X → ℕ} (hm : Primrec m) (ha : Primrec a) (hL : Primrec L)
    (hh : Primrec h) (hi : Primrec inc) : Primrec fun x => calls (m x) (a x) (L x) (h x) (inc x) := by
  have hr := Primrec.nat_mul.comp (primrec_rows.comp hm) (primrec_basisCount.comp hm)
  have hc := Primrec.nat_mul.comp (primrec_checkRows.comp hm) (primrec_basisCount.comp hm)
  have prep := Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 108) hr) (Primrec.nat_add.comp ha (.const 2))
  have shared := Primrec.nat_mul.comp (Primrec.nat_mul.comp prep (Primrec.nat_add.comp (.const 1) hi))
    (Primrec.nat_add.comp hL (Primrec.nat_mul.comp hm hh))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) (primrec_pencilOrder.comp hm)) shared)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) hm) hc) hL)

theorem primrec_groups {b W : X → ℕ} (hb : Primrec b) (hw : Primrec W) :
    Primrec fun x => BatchRows.groups (b x) (W x) := by
  simpa only [BatchRows.groups,Nat.ceilDiv_eq_add_pred_div] using
    Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp hb hw) (.const 1)) hw

theorem primrec_accept {j m a b W C : X → ℕ} (hj : Primrec j) (hm : Primrec m) (ha : Primrec a)
    (hb : Primrec b) (hw : Primrec W) (hc : Primrec C) :
    Primrec fun x => accept (j x) (m x) (a x) (b x) (W x) (C x) := by
  have hden := Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp hj (.const 2))
  have hnum := Primrec.nat_add.comp hj (.const 4)
  have htotal := Primrec.nat_add.comp (Primrec.nat_mul.comp hc (primrec_groups hb hw))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) ha) hb)
  exact Primrec.nat_lt.decide.comp (primrecNatPow.comp htotal hden)
    (Primrec.nat_mul.comp (primrecNatPow.comp hb hden) (primrecNatPow.comp hm hnum))

end Interchange.TemplateCost

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateMasks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical reconstruction of rectangle matrices and incidence bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateMasks

open InterchangeROMRepair.Raw FlatAtlas KernelComputableAddress StageLedger

variable {X : Type} [Primcodable X]

theorem primrec_matrix {bits : X → List Bool} {l t : X → ℕ}
    (hs : Primrec bits) (hl : Primrec l) (ht : Primrec t) : EntryPR fun x => matrix (bits x) (l x) (t x) :=
  primrec_ident.add (EntryPR.mult ht
    (primrec_flag true (hs.comp .fst) (hl.comp .fst) (ht.comp .fst) (Primrec.snd.comp .snd) (Primrec.fst.comp .snd))
    (primrec_flag false (hs.comp .fst) (hl.comp .fst) (ht.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))

theorem primrec_degree {bits : X → List Bool} {l t v : X → ℕ} (s : Bool)
    (hs : Primrec bits) (hl : Primrec l) (ht : Primrec t) (hv : Primrec v) :
    Primrec fun x => degree (bits x) (l x) (t x) s (v x) :=
  primrec_rangeSum ht (primrec_flag s (hs.comp .fst) (hl.comp .fst) (ht.comp .fst) .snd (hv.comp .fst)).to₂

end Interchange.TemplateMasks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite ROM for a recursive interchange node

The header stores the ground characteristic, native radix, number of main
coordinates, reserve dimension, label and rectangle counts, rank, and maximum
incidence. The remaining tables hold both incidence masks, all native chart
words, the two minor selections, its inverse, and the ground-field repair.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template

open InterchangeROMRepair

namespace Data

noncomputable def Valid (j threshold : ℕ) (x : Data) : Prop :=
  x.sizeChecks threshold ∧ x.degreeChecks ∧
  NumericMinor.laws x.modulusIndex x.labels x.rank x.labelMatrix (Raw.read x.rank x.middle) x.row x.col ∧
  FlatAtlas.valid x.b x.a x.m x.labels x.rectangles x.mask x.chart = true ∧
  Raw.Valid x.modulusIndex (Raw.rowCount x.m) (Raw.checkCount x.m) x.m (Sizes.pencilOrder x.m)
    (Raw.halfCode x.modulusIndex) x.repair ∧
  TemplateCost.accept j x.m x.a x.b x.width x.calls = true

noncomputable instance instDecidableValid (j threshold : ℕ) (x : Data) : Decidable (Valid j threshold x) :=
  inferInstanceAs (Decidable (x.sizeChecks threshold ∧ x.degreeChecks ∧
    NumericMinor.laws _ _ _ _ _ _ _ ∧ _ = true ∧ Raw.Valid _ _ _ _ _ _ _ ∧ _ = true))

theorem primrec_width : Primrec width := TemplateCost.primrec_width (primrec_header 2) (primrec_header 4)
theorem primrec_calls : Primrec calls := TemplateCost.primrec_calls (primrec_header 2) (primrec_header 3)
  (primrec_header 4) (primrec_header 6) (primrec_header 7)

theorem primrec_sizeChecks : PrimrecRel sizeChecks := by
  let h (i) := (primrec_header i).comp (Primrec.snd (α:=ℕ) (β:=Data))
  exact ((Generator.primrecPrime.comp (h 0)).and ((Primrec.nat_lt.comp (.const 2) (h 0)).and
    ((Generator.primrecPrime.comp (h 1)).and ((Primrec.nat_lt.comp .fst (h 1)).and
    ((Primrec.nat_lt.comp (primrec_width.comp .snd) (h 1)).and ((Primrec.nat_le.comp (.const 2) (h 2)).and
    ((Primrec.nat_lt.comp (.const 0) (h 4)).and
    ((Primrec.eq.comp (Primrec.list_length.comp (primrec_row.comp .snd)) (h 6)).and
      (Primrec.eq.comp (Primrec.list_length.comp (primrec_col.comp .snd)) (h 6)))))))))).primrecRel

theorem primrec_degreeChecks : PrimrecPred degreeChecks := by
  have side (s : Bool) : PrimrecPred fun x : Data => ∀ v < x.labels,
      TemplateMasks.degree x.mask x.labels x.rectangles s v ≤ x.inc :=
    Raw.bounded (primrec_header 4) (Primrec.nat_le.comp
      (TemplateMasks.primrec_degree s (primrec_mask.comp .fst) ((primrec_header 4).comp .fst)
      ((primrec_header 5).comp .fst) .snd) ((primrec_header 7).comp .fst))
  exact (side false).and (side true)

end Data
end Interchange.Template

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateSearch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One search over all finite interchange control tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template

open InterchangeROMRepair

namespace Data

variable {X : Type} [Primcodable X]

theorem primrec_valid {j t : X → ℕ} {x : X → Data} (hj : Primrec j) (ht : Primrec t) (hx : Primrec x) :
    PrimrecPred fun v => Valid (j v) (t v) (x v) := by
  let h (i) := (primrec_header i).comp hx
  have hp := primrec_modulusIndex.comp hx
  have hw := primrec_width.comp hx
  have hm := h 2
  have hlabel := TemplateMasks.primrec_matrix (primrec_mask.comp hx) (h 4) (h 5)
  have minor := NumericMinor.primrec_laws hp (h 4) (h 6) hlabel
    (Raw.primrec_read (h 6) (primrec_middle.comp hx)) (primrec_row.comp hx) (primrec_col.comp hx)
  have charts := FlatAtlas.primrec_valid (h 1) (h 3) hm (h 4) (h 5)
    (primrec_mask.comp hx) (primrec_chart.comp hx)
  have repair := Raw.primrec_valid hp (Raw.primrec_rowCount.comp hm) (Raw.primrec_checkCount.comp hm)
    hm (Sizes.primrec_pencilOrder.comp hm) (Raw.primrec_halfCode.comp hp) (primrec_repair.comp hx)
  have contract := TemplateCost.primrec_accept hj hm (h 3) (h 1) hw (primrec_calls.comp hx)
  exact (primrec_sizeChecks.comp ht hx).and ((primrec_degreeChecks.comp hx).and
    (minor.and ((Primrec.eq.comp charts (.const true)).and (repair.and (Primrec.eq.comp contract (.const true))))))

end Data
end Interchange.Template

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateJointParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint computed Fourier, interchange and reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Filter DigitPacking KernelPass.ComputableSyntax Controlled

theorem exponent_pr : Primrec exponent := .fst
theorem positionLow_pr : Primrec positionLow := Primrec.fst.comp Primrec.snd
theorem positionHigh_pr : Primrec positionHigh := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

noncomputable def nativeIndex (p : Guess) := 2*exponent p+2

theorem native_exponent (p : Guess) : Generator.targetExponent (nativeIndex p) = Generator.midExponent (exponent p) := by
  unfold Generator.targetExponent Generator.midExponent nativeIndex
  push_cast
  ring_nf

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concrete CRT batches at the common computable acceptance threshold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open IntegerMultiplication Code Space DigitPacking FixedPoint Controlled CRTDispatch
open CandidateParameters

noncomputable section

variable (degree : ℕ) (pos : 0 < degree) (rho : Guess → ℝ) (h₀ : ∀ p, 0 ≤ rho p) (h₁ : ∀ p, rho p ≤ 1)
variable (inv : Bool) (p : Guess)

noncomputable def peak (arena : Guess → ℕ → ℕ) (p : Guess) (n : ℕ) := arena p n+n+n

end
end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the space fences

Two passes over the first input word place immutable boundary bits at the
two signed addresses `-n` and `n` on every initially blank work tape. The
input is read-only. All heads return to their initial positions. The five
control states and transition table are independent of the input length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.FenceInit

open IntegerMultiplication TM

/-- The two sweeps mark opposite ends on the same work tapes. -/
noncomputable def setEnd {A : Type} (right : Bool) (c : Cell A) : Cell A :=
  if right then (c.1, c.2.1, true) else (c.1, true, c.2.2)

noncomputable def ops {A I : Type} (s : Option I → Cell A) (mi mw : Move)
    (f : Cell A → Cell A) : Option I → Cell A × Move
  | none => (s none, mi)
  | some i => (f (s (some i)), mw)

noncomputable def rule {A I : Type} [DecidableEq A] (sep blank : A) : Rule (Cell A) Control (Option I)
  | .scan right, s =>
    if (s none).1 = sep then some (.rewind right, ops s .stay .stay (setEnd right))
    else some (.scan right, ops s .right (direction right) id)
  | .rewind right, s =>
    if (s none).1 = blank then
      some (if right then .scan false else .done, ops s .right (direction right) id)
    else some (.rewind right, ops s .left (direction (!right)) id)
  | .done, _ => none

end Uniform.FenceInit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common tape layout for generation, ROM decoding and interpretation

The generator's alphabet has four nonblank symbols. Its dedicated tapes can
use four existing ROM tags to store them. Consequently generation, decoding,
table duplication and interpretation all use one finite physical alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorPipeline
open IntegerMultiplication TM Turing Turing.ToPartrec Turing.PartrecToTM2 Universal
variable {A I : Type} {M : ℕ}

noncomputable abbrev Index (I : Type) := K' ⊕ Universal.Index I

end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPresentation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform computable presentations for families of finite alphabets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open CommonAlphabet

/-- A fixed computable representation for the elements of varying numbered types.
Encoding and decoding agree with the specified enumeration on actual elements. -/
structure Presentation {T : ℕ → Type} (N : ∀ j, CNumbering (T j))
    (R : Type) [Primcodable R] where
  view (j : ℕ) : T j → R
  size_eff : Computable (fun j => (N j).size)
  encode : ℕ → R → ℕ
  encode_eff : Computable₂ encode
  decode : ℕ → ℕ → R
  decode_eff : Computable₂ decode
  encode_view : ∀ j x, encode j (view j x) = ((N j).equiv x).val
  decode_rank : ∀ j x, decode j ((N j).equiv x).val = view j x

namespace Presentation

variable {T U : ℕ → Type} {N : ∀ j, CNumbering (T j)} {M : ∀ j, CNumbering (U j)}
variable {R S : Type} [Primcodable R] [Primcodable S]

/-- Use each label's ordinal itself as its representation. -/
noncomputable def scalar (N : ∀ j, CNumbering (T j)) (hn : Computable fun j => (N j).size) :
    Presentation N ℕ where
  view j x := ((N j).equiv x).val
  size_eff := hn
  encode _ x := x
  encode_eff := Computable.snd
  decode _ x := x
  decode_eff := Computable.snd
  encode_view _ _ := rfl
  decode_rank _ _ := rfl

/-- Products use the right-hand cardinality as the radix for the pair of labels. -/
noncomputable def prod (a : Presentation N R) (b : Presentation M S) :
    Presentation (fun j => (N j).prod (M j)) (R × S) where
  view j x := (a.view j x.1, b.view j x.2)
  size_eff := Primrec.nat_mul.to_comp.comp a.size_eff b.size_eff
  encode j x := b.encode j x.2 + (M j).size * a.encode j x.1
  encode_eff := Primrec.nat_add.to_comp.comp
    (b.encode_eff.comp Computable.fst (Computable.snd.comp Computable.snd))
    (Primrec.nat_mul.to_comp.comp (b.size_eff.comp Computable.fst)
      (a.encode_eff.comp Computable.fst (Computable.fst.comp Computable.snd)))
  decode j c := (a.decode j (c / (M j).size), b.decode j (c % (M j).size))
  decode_eff := by
    have size := b.size_eff.comp (Computable.fst (α := ℕ) (β := ℕ))
    exact (a.decode_eff.comp Computable.fst (Primrec.nat_div.to_comp.comp Computable.snd size)).pair
      (b.decode_eff.comp Computable.fst (Primrec.nat_mod.to_comp.comp Computable.snd size))
  encode_view j x := by
    dsimp only
    rw [a.encode_view, b.encode_view]
    rfl
  decode_rank j x := by
    have digits := finProdFinEquiv.symm_apply_apply ((N j).equiv x.1, (M j).equiv x.2)
    exact (congrArg (fun p : Fin (N j).size × Fin (M j).size =>
      (a.decode j p.1.val, b.decode j p.2.val)) digits).trans
      (Prod.ext (a.decode_rank j x.1) (b.decode_rank j x.2))

/-- The right summand follows all labels in the left summand. -/
noncomputable def sum (p : Presentation N R) (q : Presentation M S) :
    Presentation (fun j => (N j).sum (M j)) (R ⊕ S) where
  view j := Sum.map (p.view j) (q.view j)
  size_eff := Primrec.nat_add.to_comp.comp p.size_eff q.size_eff
  encode j x := Sum.casesOn x (p.encode j) (fun t => (N j).size + q.encode j t)
  encode_eff := (Computable.sumCasesOn Computable.snd
    (p.encode_eff.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
    (Primrec.nat_add.to_comp.comp (p.size_eff.comp (Computable.fst.comp Computable.fst))
      (q.encode_eff.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂).to₂
  decode j k := bif decide (k < (N j).size) then Sum.inl (p.decode j k)
    else Sum.inr (q.decode j (k - (N j).size))
  decode_eff := (Computable.cond
    (Primrec.nat_lt.decide.to_comp.comp Computable.snd (p.size_eff.comp Computable.fst))
    (Computable.sumInl.comp p.decode_eff)
    (Computable.sumInr.comp (q.decode_eff.comp Computable.fst
      (Primrec.nat_sub.to_comp.comp Computable.snd (p.size_eff.comp Computable.fst))))).to₂
  encode_view j x := by
    cases x with
    | inl a => exact p.encode_view j a
    | inr b => exact congrArg ((N j).size + ·) (q.encode_view j b)
  decode_rank j x := by
    cases x with
    | inl a =>
      rw [show (((N j).sum (M j)).equiv (Sum.inl a)).val = ((N j).equiv a).val from rfl]
      simp [((N j).equiv a).isLt, p.decode_rank]
    | inr b =>
      rw [show (((N j).sum (M j)).equiv (Sum.inr b)).val = (N j).size + ((M j).equiv b).val from rfl]
      simp [q.decode_rank]

end Presentation
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorFunction
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable representations of the finite arrays in a serialized controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet

variable {X R S : Type} [Primcodable X] [Primcodable R] [Primcodable S]

namespace Presentation
variable {T U : ℕ → Type} {N : ∀ j, CNumbering (T j)} {M : ∀ j, CNumbering (U j)}

/-- The function table is stored as an array in argument-number order. -/
noncomputable def arrow (hsize : Computable fun j => (N j).size) (b : Presentation M S) :
    Presentation (fun j => (N j).arrow (M j)) (List S) where
  view j f := (N j).all.map (fun x => b.view j (f x))
  size_eff := primrecNatPow.to_comp.comp b.size_eff hsize
  encode j xs := CNumbering.encodeBase (M j).size (xs.map (b.encode j))
  encode_eff := CNumbering.primrec_encodeBase.to_comp.comp (b.size_eff.comp Computable.fst)
    (computable_map Computable.snd (b.encode_eff.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
      (b.decode_eff.comp Computable.fst (Computable.const 0)))
  decode j c := (CNumbering.decodeBase (M j).size c (N j).size).map (b.decode j)
  decode_eff := by
    apply computable_map (fallback := fun _ => 0) _ _ (Computable.const 0)
    · have core : Primrec (fun x : ℕ × ℕ × ℕ => CNumbering.decodeBase x.1 x.2.1 x.2.2) :=
        CNumbering.primrec_decodeBase Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      exact core.to_comp.comp ((b.size_eff.comp Computable.fst).pair
        (Computable.snd.pair (hsize.comp Computable.fst)))
    · exact (b.decode_eff.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  encode_view j f := by
    simpa [List.map_map,Function.comp_def,b.encode_view] using CNumbering.encodeBase_arrow (N j) (M j) f
  decode_rank j f := by
    rw [CNumbering.decodeBase_arrow_symm (N j) (M j) ((N j).arrow (M j) |>.equiv f)]
    simp [List.map_map,Function.comp_def,b.decode_rank]

end Presentation
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable ranks for every state of the fixed-width alphabet simulator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.CNumbering (phases)

namespace Generator
open CommonAlphabet IntegerMultiplication

namespace Phase

variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
variable (w : ℕ → ℕ) (ha : Computable fun x => (a x).size)
  (hq : Computable fun x => (q x).size) (hw : Computable w)

noncomputable def actions : Presentation (fun x => i.arrow ((a x).prod CNumbering.move)) Actions :=
  Presentation.arrow (Computable.const i.size)
    ((Presentation.scalar a ha).prod (Presentation.scalar (fun _ => CNumbering.move) (Computable.const 3)))

noncomputable def cached : Presentation (fun x => i.arrow (a x)) (List ℕ) :=
  Presentation.arrow (Computable.const i.size) (Presentation.scalar a ha)

noncomputable def ternaryActions : Presentation (fun _ => i.arrow (CNumbering.ternary.prod CNumbering.move)) Actions :=
  actions (fun _ => CNumbering.ternary) i (Computable.const 3)

/-- One four-way sum suffices independently of every alphabet and state cardinality. -/
noncomputable def states : Presentation (fun x => CNumbering.controller (a x) (q x) i (w x)) State := by
  let pc := Presentation.scalar q hq
  let cache := cached a i ha
  let op := actions a i ha
  let pos := Presentation.scalar (fun x => CNumbering.fin (w x)) hw
  let mode := Presentation.scalar (fun _ => CNumbering.mode) (Computable.const 3)
  let trit := Presentation.scalar (fun _ => CNumbering.ternary) (Computable.const 3)
  let buf := Presentation.arrow (Computable.const i.size)
    (Presentation.arrow (N := fun x => CNumbering.fin (w x)) hw trit)
  let body := (pc.prod cache).sum ((pc.prod (op.prod (mode.prod pos))).sum
    ((pc.prod (buf.prod pos)).sum (pc.prod (cache.prod pos))))
  exact ⟨fun x v => body.view x (CNumbering.splitPhase (w x) v), body.size_eff,body.encode,
    body.encode_eff,body.decode,body.decode_eff,
    fun x v => body.encode_view x (CNumbering.splitPhase (w x) v),
    fun x v => body.decode_rank x (CNumbering.splitPhase (w x) v)⟩

noncomputable def view (x : ℕ) : PC (A x) (Q x) I (w x) → State
  | .ready z c => ready ((q x).equiv z).val (i.all.map (fun l => ((a x).equiv (c l)).val))
  | .work z op mode j => work ((q x).equiv z).val (i.all.map (fun l =>
      (((a x).equiv (op l).1).val,(CNumbering.move.equiv (op l).2).val))) (CNumbering.mode.equiv mode).val j.val
  | .readBlock z b j => read ((q x).equiv z).val (i.all.map fun l =>
      (List.finRange (w x)).map fun k => (CNumbering.ternary.equiv (b l k)).val) j.val
  | .rewind z c j => rewind ((q x).equiv z).val (i.all.map (fun l => ((a x).equiv (c l)).val)) j.val

noncomputable def ranks (r : I → Option Bool) : List ℕ :=
  i.all.map (fun l => (CNumbering.ternary.equiv (r l)).val)

noncomputable def moves (op : I → Option Bool × TM.Move) : Actions :=
  i.all.map (fun l => ((CNumbering.ternary.equiv (op l).1).val,(CNumbering.move.equiv (op l).2).val))

noncomputable def observe (x : ℕ) (step : Option (PC (A x) (Q x) I (w x) × (I → Option Bool × TM.Move))) :=
  step.map fun t => (view a q i w x t.1,moves i t.2)

end Phase
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseLists
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable operations on the read buffer of the alphabet controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open CommonAlphabet

variable {X R S T : Type} [Primcodable X] [Primcodable R] [Primcodable S] [Primcodable T]

namespace PhaseLists

/-- The scalar representation of every track's pending one-block read. -/
noncomputable def bufferView {I : Type} {w : ℕ} (indices : CNumbering I) (buf : I → Letters w) : List (List ℕ) :=
  indices.all.map fun u => (CNumbering.fin w).all.map fun k => (CNumbering.ternary.equiv (buf u k)).val

end PhaseLists
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseReady
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The simulated source transition in the generated alphabet controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open CommonAlphabet IntegerMultiplication
variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
  (ha : Computable fun x => (a x).size)
  (rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ))

/-- Form the source read-tuple rank, consult the source machine and unpack the
simultaneous action tuple for the first writing phase. -/
noncomputable def execReady (x : ℕ) (r : List ℕ) (v : ℕ × List ℕ) : Option (State × Actions) :=
  (rows x (v.1,CNumbering.encodeBase (a x).size v.2)).map fun z =>
    (work z.1 ((actions a i ha).decode x z.2) 0 0,r.map fun s => (s,1))

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlphabetRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a varying finite source alphabet to one computable ROM family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open CommonAlphabet IntegerMultiplication
variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
  (ha : Computable fun x => (a x).size) (hq : Computable fun x => (q x).size)
  (blank : ∀ x, A x) (hb : Computable fun x => ((a x).equiv (blank x)).val)
  (rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (hrws : Computable₂ rows)

noncomputable def next (x : ℕ) (r : List ℕ) : State → Option (State × Actions) :=
  Sum.elim (execReady a i ha rows x r) (active (a x).size i.size ((a x).equiv (blank x)).val r)

variable {X : Type} [Primcodable X]

set_option quotPrecheck false
local notation "p" => states a q i (fun x => (a x).size) (ha := ha) (hq := hq) (hw := ha)
local notation "dataReads" => cached (fun _ => CNumbering.ternary) i (Computable.const 3)

/-- The numerical rule has precisely the interface used by ROM generation.
The state and read-tuple ordinals are those of the existing block controller. -/
noncomputable def packed (x : ℕ) (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
  (next a i ha blank rows x ((dataReads).decode x s.2) ((p).decode x s.1)).map fun z =>
    ((p).encode x z.1,(ternaryActions i).encode x z.2)

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStackFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numeric transitions of the two-phase stack compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.StackRows
open CommonAlphabet.CNumbering

noncomputable def cmds (f : ℕ → ℕ → ℕ) (a i acts tops : ℕ) : ℕ :=
  encodeBase ((a+1)*3) ((List.range i).map fun k =>
    f (digit (a+2) acts k) (digit (a+1) tops k))

/-- One row of the compiled tape machine, given one row function of the source
stack machine. `a`, `q` and `i` count the source letters, states and tapes. -/
noncomputable def row (a q i : ℕ) (orig : ℕ × ℕ → Option (ℕ × ℕ)) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let b := (a+2)^i
  if p.1 < q then
    (orig p).map fun z => (q + (z.2+b*z.1), cmds first a i z.2 p.2)
  else
    let z := p.1-q
    some (z/b, cmds second a i (z%b) p.2)

end Generator.StackRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transitions for the public output compactor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows

open CommonAlphabet.CNumbering

/-- Replace the digit of a finite buffer, retaining all other digits. -/
noncomputable def storeDigit (w buf j v : ℕ) :=
  encodeBase 3 ((List.range w).map fun k => if k=j then v else digit 3 buf k)

noncomputable def row (w : ℕ) (decode : ℕ → ℕ) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let src := digit 4 p.2 0
  let dst := digit 4 p.2 1
  let move (q i j : ℕ) := some (q,operations src dst i j)
  let body := p.1-2
  let tail := body-scanCount w
  if p.1 = 0 then
    if dst = 0 then move 1 1 2 else move (backState w 0) 1 0
  else if p.1 = 1 then none
  else if body < scanCount w then
    let idx := body%w
    let buf := storeDigit w (body/w) idx (src-1)
    let dest := if idx+1 < w then scanState w buf (idx+1) else emitState w (decode buf)
    move dest 2 1
  else if tail < 3 then
    if tail = 0 then move (backState w 0) 1 0
    else some (scanState w 0 0,operations src (tail+1) 1 2)
  else
    let idx := tail-3
    move (if idx+1 < w then backState w (idx+1) else 0) 0 1

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStackRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition rows of the physical stack-machine compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.StackRows

open IntegerMultiplication CommonAlphabet
variable {A Q I : Type}

/-- Encoded source step: the action vector is an `(a.size+2)`-ary number,
and the input tops form an `(a.size+1)`-ary number on exactly `i.size` tapes. -/
noncomputable def Sources (a : CNumbering A) (q : CNumbering Q) (i : CNumbering I) (m : SM.Rule A Q I)
    (orig : ℕ × ℕ → Option (ℕ × ℕ)) : Prop := ∀ s top,
  orig ((q.equiv s).val,((i.arrow a.option).equiv top).val) =
    (m s top).map fun z => ((q.equiv z.1).val,((i.arrow (action a)).equiv z.2).val)

end Generator.StackRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactRanks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact ranks of the public compactor's control and tape commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows

open IntegerMultiplication CommonAlphabet CNumbering StackRows

noncomputable abbrev buffer (w : ℕ) := (CNumbering.fin w).arrow ternary
noncomputable abbrev rankBuf {w : ℕ} (v : Letters w) := ((buffer w).equiv v).val
noncomputable abbrev rankState {w : ℕ} (s : Compact.Phase w) := ((compact w).equiv s).val
noncomputable abbrev rankLetter (x : Public.Letter) := (publicLetter.equiv x).val
noncomputable abbrev rankTernary (x : Option Bool) := (ternary.equiv x).val

@[simp] theorem rank_prev (w : ℕ) : rankState (.prev : Compact.Phase w) = 0 := by
  apply option_none

@[simp] theorem rank_done (w : ℕ) : rankState (.done : Compact.Phase w) = 1 := by
  change ((((buffer w).prod (fin w)).sum (ternary.sum (fin w))).option.option.equiv (some none)).val = 1
  simp

@[simp] theorem rank_scan {w : ℕ} (v : Letters w) (j : Fin w) :
    rankState (.scan v j) = scanState w (rankBuf v) j.val := by
  change ((((buffer w).prod (fin w)).sum (ternary.sum (fin w))).option.option.equiv
    (some (some (.inl (v,j))))).val = _
  simp only [option_some]
  rfl

@[simp] theorem rank_emit (w : ℕ) (v : Option Bool) :
    rankState (.emit v : Compact.Phase w) = emitState w (rankTernary v) := by
  change ((((buffer w).prod (fin w)).sum (ternary.sum (fin w))).option.option.equiv
    (some (some (.inr (.inl v))))).val = _
  simp only [option_some]
  rfl

@[simp] theorem rank_back {w : ℕ} (j : Fin w) :
    rankState (.back j) = backState w j.val := by
  change ((((buffer w).prod (fin w)).sum (ternary.sum (fin w))).option.option.equiv
    (some (some (.inr (.inr j))))).val = _
  simp only [option_some]
  rfl

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactOneHot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform generation of output-compactor rows for one-hot word alphabets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows
open IntegerMultiplication CommonAlphabet CNumbering

/-- Decode a complete ternary buffer using the first set marker. A separate finite
output classifier recognizes the candidate's zero and one output symbols. -/
noncomputable def classify (w blank : ℕ) (decode : ℕ → ℕ) (buf : ℕ) :=
  decode (OneHot.decode blank (decodeBase 3 buf w))

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExpandFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition formulas for public input expansion -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.ExpandRows
open CommonAlphabet.CNumbering

noncomputable def row (size w bit0 bit1 sep : ℕ) (enc : ℕ × ℕ → ℕ) (p : ℕ × ℕ) :
    Option (ℕ × ℕ) :=
  rowCore size w bit0 bit1 sep enc p.1 (digit 4 p.2 0) (digit 4 p.2 1)

end Generator.ExpandRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transition rows under a fixed physical tape route

A routed read vector is restricted to its active coordinates. Each action
on an inactive tape writes back that coordinate's read symbol and keeps its
head still. Both operations on tuple ranks are fixed finite tables, also
when the original control varies with the candidate index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Routing

open CommonAlphabet IntegerMultiplication TM

variable {G H A I J : Type}

/-- Look up a natural number indexed by a ranked element of a fixed finite type. -/
noncomputable def lookup (n : CNumbering G) (f : G → ℕ) (x : ℕ) : ℕ :=
  (List.ofFn fun k => f (n.equiv.symm k)).getD x 0

theorem lookup_rank (n : CNumbering G) (f : G → ℕ) (x : G) :
    lookup n f (n.equiv x).val = f x := by
  simp [lookup,List.getD_eq_getElem?_getD]

theorem primrec_lookup (n : CNumbering G) (f : G → ℕ) : Primrec (lookup n f) :=
  (Primrec.list_getD 0).comp (Primrec.const _) Primrec.id

/-- A fixed numeric table with independent row and column numberings. -/
noncomputable def lookup₂ (g : CNumbering G) (h : CNumbering H) (f : G → H → ℕ) (x y : ℕ) : ℕ :=
  ((List.ofFn fun i => List.ofFn fun j => f (g.equiv.symm i) (h.equiv.symm j)).getD x []).getD y 0

variable (r : Pipeline.Route I J) (a : CNumbering A) (i : CNumbering I) (k : CNumbering J)

/-- Rank of the tuple of symbols seen by the local rule. -/
noncomputable def restrictRead : ℕ → ℕ := lookup (k.arrow a) fun read => ((i.arrow a).equiv (read ∘ r.index)).val

/-- Rank of the full physical action, holding inactive tapes on their symbols. -/
noncomputable def extendAction : ℕ → ℕ → ℕ :=
  lookup₂ (k.arrow a) (i.arrow (a.prod CNumbering.move)) fun read op =>
    ((k.arrow (a.prod CNumbering.move)).equiv (r.put op (fun j => (read j,Move.stay)))).val

/-- Route an indexed family of ranked transitions through fixed physical tape coordinates. -/
noncomputable def rows (localRows : Rows) : Rows := fun j p =>
  (localRows j (p.1,restrictRead r a i k p.2)).map
    (fun op => (op.1,extendAction r a i k p.2 op.2))

end Generator.Routing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlignRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows of the output-head alignment wrapper -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Alignment

open CommonAlphabet IntegerMultiplication TM Routing

variable {A I : Type} (a : CNumbering A) (i : CNumbering I)

noncomputable abbrev Reads := i.option.arrow a
noncomputable abbrev OldOps := i.arrow (a.prod CNumbering.move)
noncomputable abbrev Ops := i.option.arrow (a.prod CNumbering.move)

/-- `false` and `true` are digits zero and one in the sign field. -/
noncomputable def bval (b : Bool) := (CNumbering.bool.equiv b).val

noncomputable def readOld := lookup (Reads a i) fun r => ((i.arrow a).equiv (fun k => r (some k))).val

noncomputable def staying := lookup (Reads a i) fun r => ((Ops a i).equiv
    (Align.banks (stationary r) (r none,.stay))).val
noncomputable def booting (marker : A) := lookup (Reads a i) fun r => ((Ops a i).equiv
    (Align.banks (stationary r) (marker,.stay))).val

noncomputable def tagged [DecidableEq A] (marker : A) := lookup (Reads a i) fun r =>
  if r none = marker then 1 else 0

noncomputable def unwindAction [DecidableEq I] [DecidableEq A] (out : I) (blank marker : A) :=
  lookup ((Reads a i).prod CNumbering.bool) fun (r,b) =>
    ((Ops a i).equiv (if r none = marker then Align.banks (stationary r) (blank,.stay)
      else Align.banks (fun j => (r (some j), if j=out then Align.toward b else .stay)) (r none,.left))).val

noncomputable def newSign [DecidableEq A] (out : I) (marker : A) :=
  lookup₂ ((Reads a i).prod CNumbering.bool) (OldOps a i) fun (r,b) o =>
    bval (Align.foldSign (decide (r none = marker)) b (o out).2)

noncomputable def newAction [DecidableEq A] (out : I) (marker : A) :=
  lookup₂ ((Reads a i).prod CNumbering.bool) (OldOps a i) fun (r,b) o =>
    ((Ops a i).equiv (Align.banks o (r none, Align.foldMove (decide (r none = marker)) b (o out).2))).val

variable [DecidableEq I] [DecidableEq A] (out : I) (blank marker : A)

/-- A row of the extended machine. The input and output tuples include its folded distance tape. -/
noncomputable def rows (size entry : ℕ → ℕ) (orig : Rows) : Rows := fun j (p,r) =>
  let k := (p-2)/2
  let b := (p-2)%2
  let rb := signedRead r b
  if p=0 then some (runTag (entry j) 0, booting a i marker r)
  else if p=1 then none
  else if k < size j then
    some (((orig j (k, readOld a i r)).map (fun (q,o) =>
      (runTag q (newSign a i out marker rb o), newAction a i out marker rb o))).getD
        (unwindTag (size j) b, staying a i r))
  else some (if tagged a i marker r = 1 then 1 else unwindTag (size j) b,
    unwindAction a i out blank marker rb)

end Generator.Alignment

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSequenceRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform transition rows for physical sequencing and alphabet extension -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

/-- A total computable numerical evaluator agrees with every physical transition at
a valid program counter and read tuple. Both arguments of the evaluator are unbounded. -/
noncomputable def EffectiveRows {A I : Type} {Q : ℕ → Type} (a : CNumbering A) (i : CNumbering I)
    (q : ∀ j, CNumbering (Q j)) (m : ∀ j, Rule A (Q j) I) : Prop :=
  ∃ f : Routing.Rows, Computable₂ f ∧ ∀ j s h,
    f j (((q j).equiv s).val, ((i.arrow a).equiv h).val) =
      (m j s h).map fun z => (((q j).equiv z.1).val, ((i.arrow (a.prod CNumbering.move)).equiv z.2).val)

namespace EffectiveRows
variable {A I J : Type} {Q R : ℕ → Type}
variable {a : CNumbering A} {i : CNumbering I} {q : ∀ j, CNumbering (Q j)}
  {r : ∀ j, CNumbering (R j)} {m : ∀ j, Rule A (Q j) I} {n : ∀ j, Rule A (R j) I}

noncomputable def holdRank (a : CNumbering A) (i : CNumbering I) : ℕ → ℕ :=
  Routing.lookup (i.arrow a) fun read =>
    ((i.arrow (a.prod CNumbering.move)).equiv fun k => (read k,Move.stay)).val

/-- Write back each current letter and enter the successor phase on a halting first row. -/
noncomputable def sequence (a : CNumbering A) (i : CNumbering I) (count entry : ℕ → ℕ) (f g : Routing.Rows) :
    Routing.Rows := fun j p =>
  bif decide (p.1 < count j) then
    some ((f j p).getD (count j + entry j, holdRank a i p.2))
  else
    (g j (p.1 - count j, p.2)).map fun z => (count j + z.1,z.2)

end EffectiveRows
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxComplete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered transition rows for the final stack output copy

The new output tape and the copying state both have index zero. All previous
heads and runnable states shift by one. A blank at the designated source head
ends copying.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompleteRows

open IntegerMultiplication CommonAlphabet CNumbering
open StackRows (option_none option_some)

noncomputable def pack (b n : ℕ) (f : ℕ → ℕ) := encodeBase b ((List.range n).map f)

noncomputable def oldReads (b n reads : ℕ) := pack b n fun j => digit b reads (j+1)

noncomputable def keep (b reads j : ℕ) := 1+3*digit b reads j

noncomputable def oldCmd (b reads acts j : ℕ) :=
  if j = 0 then keep b reads j else digit (b*3) acts (j-1)

noncomputable def copyCmd (b k reads j : ℕ) :=
  if j = 0 then 2+3*digit b reads (k+1)
  else if j = k+1 then 2 else keep b reads j

/-- Extend an existing tape row with the physical output head and copying phase. -/
noncomputable def row (b n k : ℕ) (orig : ℕ × ℕ → Option (ℕ × ℕ)) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.1 = 0 then
    if digit b p.2 (k+1) = 0 then none else some (0, pack (b*3) (n+1) (copyCmd b k p.2))
  else (orig (p.1-1,oldReads b n p.2)).elim
    (some (0,pack (b*3) (n+1) (keep b p.2)))
    (fun z => some (z.1+1,pack (b*3) (n+1) (oldCmd b p.2 z.2)))

open _root_.OAI.Computability.IntegerMultiplication.SM (preserve)
open _root_.OAI.Computability.IntegerMultiplication.SM (right)

end Generator.CompleteRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running an active digit machine beside parked controller tapes

Each local tape can start at its own physical address. A fixed symbol
projection and update run the local rule while preserving persistent mark
tracks at their absolute addresses. Tapes outside the chosen bank retain
both their entire contents and their current head positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingBank

open IntegerMultiplication TM
open CommonAlphabet.Pipeline

variable {A B Q I J : Type}

variable {p : Track A B}

noncomputable def rule (route : Route I J) (p : Track A B) (m : Rule A Q I) := route.rule (symbols p m)

end StagingBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reusing the digit-call tapes

Each head seeks its left fence, clears every cell through the right fence,
and returns to the marked origin. The immutable marks survive the sweep, so
the next digit pair starts on the same empty fenced bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingReset

open IntegerMultiplication TM Uniform

variable {B I : Type}

noncomputable def headRule (M : Marks B) : Rule B Reset.Phase Unit := fun q h =>
  let v := h ()
  match q with
  | .seekLeft => if M.left v then some (.erase, fun _ => (v,.stay))
    else some (.seekLeft, fun _ => (v,.left))
  | .erase => if M.right v then some (.rewind, fun _ => (M.clear v,.stay))
    else some (.erase, fun _ => (M.clear v,.right))
  | .rewind => if M.origin v then some (.done, fun _ => (v,.stay))
    else some (.rewind, fun _ => (v,.left))
  | .done => none

/-- All digit tapes are erased concurrently. A finished head waits at zero. -/
noncomputable def rule [Fintype I] (M : Marks B) : Rule B (I → Reset.Phase) I :=
  Parallel.rule (fun _ => headRule M)

variable {A Q : Type}

/-- The digit-call fence is augmented with an immutable origin bit. -/
noncomputable abbrev Symbol (A : Type) := Fence.Symbol A × Bool

noncomputable def marks (blank : A) : Marks (Symbol A) :=
  ⟨fun v => v.1.2.1, fun v => v.1.2.2, Prod.snd, fun v => ((blank,v.1.2),v.2)⟩

noncomputable def symbol (R : ℕ) (z : ℤ) (a : A) : Symbol A :=
  ((a,Fence.bits (-(R : ℤ)) R z),decide (z = 0))

noncomputable def markedTape (R : ℕ) (t : Tape A) : Tape (Symbol A) :=
  ⟨t.pos, fun j => symbol R (t.pos+j) (t.view j)⟩

@[simp] theorem markedTape_absolute (R : ℕ) (t : Tape A) (z : ℤ) :
    (markedTape R t).absolute z = symbol R z (t.absolute z) := by
  simp [markedTape,Tape.absolute]

end StagingReset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPorts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wiring public digit ports to one controller register

The raw public output tape is the physical controller register that supplied
the query. The public input and the core's private tapes occupy a disjoint
bank. All other controller tapes, including the return stack, stay parked.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPorts

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline

variable {X J I : Type}

/-- The four public digit symbols have an exact representation in the fixed
controller alphabet, regardless of the original alphabet of a candidate. -/
structure Encoding (X : Type) where
  embed : Public.Letter → X
  read : X → Public.Letter
  decode : ∀ a, read (embed a) = a

noncomputable def split (shelves : J → Tape X) (working : Option I → Tape X) : Bank J I → Tape X :=
  Sum.elim shelves working

noncomputable def marked (R : ℕ) (shelves : J → Tape X) (working : Option I → Tape X) :
    Bank J I → Tape (StagingReset.Symbol X) := fun j => StagingReset.markedTape R (split shelves working j)

noncomputable def shelves : Route J (Bank J I) where
  index := Function.Embedding.inl
  localIndex := Sum.elim some (fun _ => none)
  exactIndex := by rintro i (j|j) <;> simp [eq_comm]

noncomputable def working : Route (Option I) (Bank J I) where
  index := Function.Embedding.inr
  localIndex := Sum.elim (fun _ => none) some
  exactIndex := by rintro i (j|j) <;> simp [eq_comm]

noncomputable def port (one : J) : Index I → Bank J I
  | .inl false => .inr none
  | .inl true => .inl one
  | .inr i => .inr (some i)

noncomputable def publicRoute [DecidableEq J] (one : J) : Route (Index I) (Bank J I) where
  index := ⟨port one, by rintro (b|i) (b'|j) h <;> first | cases b <;> cases b' <;> simp_all [port] | cases b <;> simp_all [port] | cases b' <;> simp_all [port] | simpa [port] using h⟩
  localIndex
    | .inl j => if j=one then some (.inl true) else none
    | .inr none => some (.inl false)
    | .inr (some i) => some (.inr i)
  exactIndex i j := by
    change _ ↔ port one i = j
    rcases i with b|i <;> rcases j with j|(_|j)
    all_goals first | cases b <;> simp [port,eq_comm] | simp [port,eq_comm]

noncomputable def copyRoute [DecidableEq J] (one : J) : Route Bool (Bank J I) where
  index := ⟨fun b => if b then .inr none else .inl one, by intro a b e; cases a <;> cases b <;> simp_all⟩
  localIndex
    | .inl j => if j=one then some false else none
    | .inr none => some true
    | .inr (some _) => none
  exactIndex b j := by
    change _ ↔ (if b then Sum.inr none else Sum.inl one) = j
    cases b <;> rcases j with j|(_|j) <;> simp [eq_comm]

noncomputable def markTrack {A : Type} (rd : X → A) (wr : A → X) : StagingBank.Track A (StagingReset.Symbol X) where
  read x := rd x.1.1
  write x a := ((wr a,x.1.2),x.2)

end StagingPorts

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A physical public digit computation on the staged tapes

Only the candidate's four public letters are mapped into the controller's
fixed alphabet. Its output head starts at the translated register top.
The other controller shelves are preserved exactly while the digit executes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCall

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts
open Bits

variable {J I Q X : Type} [DecidableEq J]

noncomputable def rule (one : J) (e : Encoding X) (m : Rule Public.Letter Q (Index I)) :=
  StagingBank.rule (publicRoute one) (markTrack e.read e.embed) m

end StagingCall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Releasing a batched permutation layer

The physical loop takes the same chronological list of forward/backward switch stages
as the packed Beneš semantics. A single bound on pass workspace applies to every prefix,
while the clock pays for all pass descriptors and the final output copy. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter IntegerMultiplication Code Space Benes

/-- The typed stage list consumed by the bounded schedule interpreter. -/
noncomputable def order (k d : ℕ) := batchOrder (width k) (batches d k)

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the full directed word to the original operand length

The per-row bound includes padded record volume, the fixed selected exponent,
and any fixed power of the logarithm of the address width. The actual number
of rows consumes one more logarithm. The ceiling in the primitive sweep clocks
and the final copy of the operand frame are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open DigitPacking Filter ShortFourier.BatchWord PhysicalWalsh.Pieces

noncomputable section

/-- Fixed-parameter time class for one physical row. -/
noncomputable def RowClock (ρ : ℝ) (clock : ℕ → ℕ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∃ l : ℕ,
  ∀ᶠ n in atTop, (clock n : ℝ) ≤ integerBudget B 0 ρ l 0 n

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective full Fourier and adjoint words

The arithmetic input header is generated by one fixed command. Each candidate
has a computably emitted row dispatcher, repeated over the actual chronological
ticket tape by a fixed finite loop. The numerical programs use the outputs of
precisely these executions throughout their admitted domain.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram
open CommonRegisters GeneratorSyntax

noncomputable section

variable {P : Type} [Primcodable P] {I : P → Type}

noncomputable def wordClock (clock : ℕ → ℕ) (n : ℕ) := 3*boxDepth (addressBits n)*clock n + n

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateTuples
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the physical permutation and Walsh rows on every parameter tuple -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer Filter

noncomputable def rowClocks (route row : ℕ → ℕ) : Clocks := ⟨route,wordClock row,wordClock row⟩

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterOutput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clocked attempt with physical product publication

All internal passes, the binary clock, rollback and the final literal output
copy execute in one transition table. The caller supplies a unary slot budget
and an already fenced trial. The space estimate for the final scan uses the
actual displacement of its frontier marks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.PublishedAttempt

open IntegerMultiplication TM

noncomputable abbrev Payload (A : Type) := Fence.Symbol A ⊕ Option Bool
noncomputable abbrev Symbol (A : Type) := Reset.Cell (Payload A) (Payload A)

end Uniform.PublishedAttempt

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduler cursor, unary candidate input, and binary clock tape layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

noncomputable abbrev Letter (A : Type) := Option Bool × PublishedAttempt.Symbol A

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotBackground
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blank symbols on the scheduler's work, clock, and output tapes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBlank

open IntegerMultiplication TM
variable {A Q I : Type}

noncomputable def emptyCell (payload : PublishedAttempt.Payload A) : PublishedAttempt.Symbol A :=
  ⟨payload, payload, false, false, false⟩

/-- The symbol at an unused address of each prepared tape. -/
noncomputable def background (rawBlank : A) (lit : PublishedAttempt.Symbol A) :
    SlotLayout.Axis I → SlotLayout.Letter A
  | .inl _ | .inr none => (none, lit)
  | .inr (some (.inl _)) => (none, emptyCell (.inl (rawBlank, false, false)))
  | .inr (some (.inr _)) => (none, emptyCell (.inr none))

/-- Exchange each tape's background with the single physical blank. -/
noncomputable def perm (rawBlank : A) (lit : PublishedAttempt.Symbol A)
    (j : SlotLayout.Axis I) : Equiv.Perm (SlotLayout.Letter A) := by
  classical
  exact match j with
    | .inl _ | .inr none => Equiv.refl _
    | .inr (some _) => Equiv.swap (background rawBlank lit j) (none, lit)

@[simp] theorem perm_cursor (rawBlank : A) (lit : PublishedAttempt.Symbol A)
    (b : Bool) (v : SlotLayout.Letter A) :
    perm (I := I) rawBlank lit (.inl b) v = v := rfl

@[simp] theorem perm_output (rawBlank : A) (lit : PublishedAttempt.Symbol A)
    (v : SlotLayout.Letter A) : perm (I := I) rawBlank lit (.inr none) v = v := rfl

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingCore
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transitions for fixed controllers and repeated digit calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.EffectiveRows
open CommonAlphabet IntegerMultiplication TM

variable {A I C V : Type} {D : ℕ → Type}

/-- Evaluate a two-dimensional finite table with any primitive-codable result. -/
noncomputable def finiteTable₂ [Inhabited V] (s : CNumbering C) (a : CNumbering A) (f : C → A → V) (u v : ℕ) : V :=
  ((List.ofFn fun k => List.ofFn fun h => f (s.equiv.symm k) (a.equiv.symm h)).getD u []).getD v default

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOffer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Giving a staged request to the public multiplier

The controller's request register becomes the translated public output tape.
The public input is on the private bank's first tape. The copy leaves every
other tape untouched, including the absolute fence and origin markers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOffer

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts

variable {X J I : Type}

/-- A common delimiter and bit alphabet for filing and offering the raw request. -/
noncomputable def alphabet [DecidableEq X] (e : Encoding X) (sentinel : X) (hm : ∀ a, sentinel ≠ e.embed a) :
    StagingCopy.Alphabet X :=
  let he : Function.Injective e.embed := Function.LeftInverse.injective e.decode
  let h : Function.Injective (fun a : Option Bool => e.embed (some a)) :=
    fun _ _ eq => Option.some.inj (he eq)
  StagingCopy.Alphabet.ofEncoders (e.embed none) sentinel _ _ h h (hm none)
    (by intro a eq; cases he eq) (by intro a eq; cases he eq)
    (fun a => hm (some a))

@[simp] theorem encoded_word (e : Encoding X) (x y : List Bool) :
    (StagingCopy.word x y).map (fun a => e.embed (some a)) = (rawWord x y).map e.embed := by
  simp [StagingCopy.word,rawWord,Public.bit,Public.sep,List.map_map,Function.comp_def]

noncomputable def rule [DecidableEq J] [DecidableEq X] (one : J) (e : Encoding X) (sentinel : X)
    (hm : ∀ a, sentinel ≠ e.embed a) :
    Rule (StagingReset.Symbol X) StagingCopy.Phase (Bank J I) :=
  StagingBank.rule (copyRoute one) (markTrack id id) (StagingCopy.rule (alphabet e sentinel hm))

end StagingOffer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPrivate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Erasing and reusing the private digit tapes

The public input head and the callee's own heads share one fenced working bank.
After a confined call their exterior cells still contain the original blank.
Resetting the bank therefore restores every private tape and head exactly,
while all controller shelves stay parked.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPrivate

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline
open StagingPorts (Encoding Bank marked)

variable {X J I Q : Type}

noncomputable def working_rule (J I : Type) [Fintype I] (blank : X) :
    Rule (StagingReset.Symbol X) (Option I → Reset.Phase) (Bank J I) :=
  StagingPorts.working.rule (StagingReset.rule (StagingReset.marks blank))

end StagingPrivate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingDigit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reusable physical digit stage

The stage moves the raw query to the dedicated input, runs the four-letter
machine on just the active tapes, and restores the private bank. The output
is left directly at the correct absolute top of the controller register.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingDigit

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts Bits

variable {J I Q X : Type} [DecidableEq J] [DecidableEq X] [Fintype I]

noncomputable def rule (one : J) (e : Encoding X) (s : X) (hs : ∀ a, s ≠ e.embed a)
    (m : Rule Public.Letter Q (Index I)) (q : Q) : Rule (StagingReset.Symbol X) (PC Q I) (Bank J I) :=
  let first := StagingOffer.rule (I:=I) one e s hs
  let second := StagingCall.rule one e m
  let clear := StagingPrivate.working_rule J I (e.embed none)
  TapeSequence.rule (TapeSequence.rule first second q) clear (fun _ => .seekLeft)

end StagingDigit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingDigit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical digit-call rows on the staging bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

namespace StagedDigit
open StagingPorts

/-- Fixed finite types may be tabulated once and for all across the family. -/
noncomputable def fixed (G : Type) [Finite G] : CNumbering G := by
  letI := Fintype.ofFinite G
  exact ⟨_,Fintype.equivFin G⟩

variable {X J I : Type} {Q : ℕ → Type} [DecidableEq J] [DecidableEq X] [Fintype I]
variable (q : ∀ j, CNumbering (Q j))

noncomputable def states (j : ℕ) : CNumbering (StagingDigit.PC (Q j) I) :=
  ((fixed StagingCopy.Phase).sum (q j)).sum (fixed (Option I → Reset.Phase))

end StagedDigit
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPublish
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the final staged word

The controller returns with the read head at the first raw product bit. A
fresh tape has remained blank at zero during the controller run. After one
stationary handoff, simultaneous right moves copy the bits contiguously,
translating the source representation into literal, unmarked output symbols.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPublish

open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq I]

noncomputable def deck (old : I → Tape A) (fresh : Tape A) : Option I → Tape A
  | some i => old i
  | none => fresh

noncomputable def active (blank : A) (x : Config A Q I) : Config A (Option Q) (Option I) :=
  ⟨some x.pc, deck x.tape (Tape.loaded blank [])⟩

noncomputable def rule (m : Rule A Q I) (src : I) (decode : A → Option Bool) (bit : Bool → A) :
    Rule A (Option Q) (Option I)
  | some q, h => match m q (fun i => h (some i)) with
    | none => some (none, fun i => (h i,.stay))
    | some (q',op) => some (some q', fun
      | some j => op j
      | none => (h none,.stay))
  | none, h => (decode (h (some src))).map fun b => (none, fun
    | none => (bit b,.right)
    | some j => (h (some j), if j=src then .right else .stay))

end StagingPublish

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transition tables for publication, fencing and output mirroring

These operations use fixed finite tables to transform the head symbols and commands.
Only the program-counter rank and the index of the source machine vary. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.EffectiveRows

open CommonAlphabet IntegerMultiplication TM Routing
variable {A I : Type} {Q : ℕ → Type} {a : CNumbering A} {i : CNumbering I}
    {q : ∀ j, CNumbering (Q j)} {m : ∀ j, Rule A (Q j) I}

/-- The mirror writes the filtered symbol to its fresh tape and follows the same movement. -/
theorem mirror (eff : EffectiveRows a i q m) (f : A → A) (out : I) :
    EffectiveRows a i.option q (fun j => ChunkWhole.Mirror.rule f out (m j)) := by
  obtain ⟨rows,hr,rc⟩ := eff
  let narrow := lookup (i.option.arrow a) fun read => ((i.arrow a).equiv fun k => read (some k)).val
  let expand := lookup (i.arrow (a.prod CNumbering.move)) fun op =>
    ((i.option.arrow (a.prod CNumbering.move)).equiv fun
        | none => (f (op out).1,(op out).2)
        | some k => op k).val
  let eval (j : ℕ) (p : ℕ × ℕ) := (rows j (p.1,narrow p.2)).map fun z => (z.1,expand z.2)
  refine ⟨eval,?_,?_⟩
  · exact Computable.option_map (hr.comp idx (state.pair ((primrec_lookup _ _).to_comp.comp heads)))
      ((Computable.fst.comp Computable.snd).pair ((primrec_lookup _ _).to_comp.comp
        (Computable.snd.comp Computable.snd)))
  · intro j s h
    simp only [eval,narrow,lookup_rank,rc,ChunkWhole.Mirror.rule]
    cases m j s (fun k => h (some k)) with
    | none => rfl
    | some z =>
      simp [expand,lookup_rank]
      apply congrArg (fun t => ((i.option.arrow (a.prod CNumbering.move)).equiv t).val)
      funext k
      cases k <;> rfl

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStaged
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal transition-table generation for protected split candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type} (d : Driver)

noncomputable abbrev num := StagedDigit.fixed

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rejecting a staged attempt without reporting a successful halt -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingReject

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def rule (bad : Q → Bool) (m : Rule A Q I) : Rule A Q I := fun q heads =>
  if bad q then some (q, fun i => (heads i, Move.stay)) else m q heads

end StagingReject

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorIndexedRules
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed fallback and all split candidates share one ROM generator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.IndexedRules
open CommonAlphabet IntegerMultiplication TM Universal

variable {A I F : Type} {Q : ℕ → Type}
variable (fallback : Rule A F I) (fast : ∀ i, Rule A (Q i) I)

noncomputable def rule : ∀ i, Rule A (State F Q i) I
  | 0 => fallback
  | i+1 => fast i

noncomputable def states (f : CNumbering F) (q : ∀ i, CNumbering (Q i)) : ∀ i, CNumbering (State F Q i)
  | 0 => f
  | i+1 => q i

end Generator.IndexedRules

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the fixed fence width from literal input

The width tape receives a block before scanning and a further block for every
bit of the first operand. Its delimiter therefore falls at the exact common
radius. The output head returns to zero while the source stays on the public
separator, preserving all source symbols.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingWidth

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)

noncomputable def emitAt (C j : ℕ) : Phase C := atIndex (block C) .emit .scan j
noncomputable def start (C : ℕ) : Phase C := emitAt C 0

end StagingWidth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical routes from public tapes to the guarded staged bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)

variable {I P Q A X Y : Type} (d : Driver)

noncomputable def publicRoute (J : Type) : Route Bool (Index J) where
  index := Function.Embedding.inl
  localIndex := Sum.elim some (fun _ => none)
  exactIndex := by intro b j; cases j <;> simp [eq_comm]

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-width Walsh records on a binary interchange tape

The real and imaginary words are consecutive in each bitstring. They occupy
identical widths, so their boundary can be recovered by halving the length of
the stored bitstring. Both conversions run in linear time and space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshSwapCodec

open IntegerMultiplication Code Strip Loom Space

noncomputable def encode (p : Dusk.Pair) : List Bool := p.1 ++ p.2

noncomputable def decode (bits : List Bool) : Dusk.Pair := cutLists ((Carry.half (ruler bits)).1,bits)

@[fun_prop] theorem encode_easy : Easy encode := by unfold encode; fun_prop

@[fun_prop] theorem decode_easy : Easy decode :=
  easy_cut (((Easy.identity.ruler.compose Carry.halfCost).compose Easy.fst).pair Easy.identity)

end PhysicalWalshSwapCodec

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedKernelProfiles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The six physical source files on the common effective parameter tuple

The scheduler enumerates every tuple. Eventual inequalities on the three
reserve parameters serve to identify one simultaneous comparison for each
requested exponent. They do not enter its executable control.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer
  SynchronizedLayers SynchronizedPermutationBudget Filter KernelPass.ComputableSyntax

/-- Choose the low reserve, high reserve and exterior mask reserve successively. -/
noncomputable def EventuallyReserves (j : ℕ) (pred : Guess → Prop) : Prop :=
  ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ᶠ D : ℕ in atTop, pred (j,a,b,D)

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJointBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource profiles of the jointly enumerated CRT procedures -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open Filter DigitPacking CandidateParameters SynchronizedPermutationBudget

/-- The four numeric reserves required by the compiled good-profile theorem. -/
noncomputable def Enough (need : ℕ → ℕ) (p : Guess) : Prop :=
  need (exponent p) ≤ positionLow p ∧ need (exponent p) ≤ positionHigh p ∧
    ⌈Generator.midExponent (exponent p)⌉₊ + 2 ≤ positionHigh p ∧ need (exponent p) ≤ exterior p

theorem eventually_enough (need : ℕ → ℕ) (j : ℕ) : EventuallyReserves j (Enough need) := by
  filter_upwards [eventually_ge_atTop (need j)] with a ha
  filter_upwards [eventually_ge_atTop (max (need j) (⌈Generator.midExponent j⌉₊+2))] with b hb
  filter_upwards [eventually_ge_atTop (need j)] with D hD
  exact ⟨ha,(le_max_left ..).trans hb,(le_max_right ..).trans hb,hD⟩

end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunOrderClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Same-exponent row clock for the effective Fourier batch schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open Filter FixedCandidate DigitPacking SynchronizedPermutationBudget

/-- The schedule has this many passes at most, even in a padded final batch. -/
noncomputable def permPassCount (N : ℕ) := (32*140^2)*(1+Nat.clog 2 (addressBits N+1))^2

/-- A complete row pays for one copy of the live array arena and every pass. -/
noncomputable def permProfileClock (tick arena : ℕ → ℕ) (N : ℕ) :=
  arena N + permPassCount N*tick N

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepFFT
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batched Fourier permutations on the tape's natural list of records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PermutationSweep
open IntegerMultiplication IntegerMultiplication.Code

/-- Emit one record at each natural tape index, retaining increasing address order. -/
noncomputable def tapeArray {A V : Type*} {n : ℕ} (rank : Fin n ≃ A) (encode : V → Tree) (v : A → V) : Tree :=
  Task.forest encode (List.ofFn (v ∘ rank))

end PermutationSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunPoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A live Fourier batch as an input to the universal native switch program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer.PermutationBatch
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking
open SynchronizedPermutationBudget SynchronizedLayers.ScheduleProgram

noncomputable section

theorem batch_bounds {D B : ℕ} {a : (Bool × ℕ) × ℕ} (valid : a ∈ Benes.batchOrder D B) :
    a.1.2 < D ∧ a.2 < B := by
  obtain ⟨stage,inside,member⟩ := List.mem_flatMap.mp valid
  obtain ⟨batch,hbatch,rfl⟩ := List.mem_map.mp member
  refine ⟨?_,List.mem_range.mp hbatch⟩
  rcases List.mem_append.mp inside with left | right
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp left
    exact List.mem_range.mp hj
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp right
    exact List.mem_range.mp (List.mem_reverse.mp hj)

end
end FixedLayer.PermutationBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBeadConvert
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary input rows in the native residue alphabet

A Boolean becomes a tally of zero or one. The same conversion code works for
any modulus admitting the two distinct symbols. A prefix tally in the header
lets both passes retain the length and order of every input row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeBeadConvert

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom InterchangeROMTable InterchangeAddress.Request

noncomputable def bitTally (b : Bool) : Tally := tally b.toNat

noncomputable def readTally (n : Tally) : Bool := List.casesOn n false (fun _ _ => true)

@[simp] theorem read_bitTally (b : Bool) : readTally (bitTally b) = b := by cases b <;> rfl

theorem easy_bitTally : Easy bitTally := Easy.finite _
theorem easy_readTally : Easy readTally := Easy.listCase false (f := fun _ => true) (Easy.const _)

/-- Native payload trees in their physical order. -/
noncomputable def padded (pad : ℕ) (bits : List Bool) : List Tree :=
  List.replicate pad (numeral 0) ++ bits.map (fun b => numeral b.toNat)

noncomputable def put (x : Tally × List Bool) : List Tally :=
  fill (tally 0) x.1 ++ x.2.map bitTally

noncomputable def takeBack (x : Tally × List Tally) : List Bool := (cutLists x).2.map readTally

theorem easy_put : Easy put := by
  unfold put
  have mapBits : Easy (fun z : Tally × List Bool => z.2.map bitTally) := Easy.snd.compose easy_bitTally.mapping
  fun_prop

theorem easy_takeBack : Easy takeBack :=
  (easy_cut easy_id).sndCompose.compose easy_readTally.mapping

@[simp] theorem get_put (n : ℕ) (l : List Bool) :
    takeBack (tally n,put (tally n,l)) = l := by
  simp [put,takeBack,cutLists,fill_eq,List.map_map,Function.comp_def]

theorem digits (n : ℕ) (l : List Bool) :
    send (put (tally n,l)) = send (padded n l) := by
  rw [← Task.forest_send, ← Task.forest_send]
  calc
    _ = Task.forest id ((put (tally n,l)).map (send : Tally → Tree)) :=
      (Task.forest_map id (send : Tally → Tree) _).symm
    _ = _ := congrArg (Task.forest id) (by simp [put,fill_eq,padded,bitTally,numeral,Function.comp_def])

/-- The all-zero prefix uses two tree cells per entry. A data bit uses at
most four cells including its link to the remaining word. -/
theorem size_padded (n : ℕ) (bits : List Bool) :
    (send (padded n bits)).count ≤ 4*(n+bits.length+1) := by
  have binary (l : List Bool) : size (l.map (fun b => numeral b.toNat)) ≤ 4*l.length+1 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have hb : size (numeral b.toNat) ≤ 3 := by cases b <;> decide
      simp only [List.map_cons,size_cons,List.length_cons]
      omega
  have full : size (padded n bits) ≤ 2*n+4*bits.length+1 := by
    induction n with
    | zero => simpa [padded] using binary bits
    | succ n ih =>
      change size (List.replicate (n+1) (numeral 0) ++ _) ≤ _
      rw [List.replicate_succ,List.cons_append,size_cons]
      have h0 : size (numeral 0) = 1 := rfl
      change size (padded n bits) ≤ _ at ih
      unfold padded at ih
      omega
  change size (padded n bits) ≤ _
  omega

theorem record_padded {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (l : List Bool) :
    record (fun x : ZMod p => numeral x.val) (n+l.length) (send (padded n l)) := by
  let v : List (ZMod p) := List.replicate n 0 ++ l.map (fieldBit p)
  have hlen : v.length = n+l.length := by simp [v]
  let s := Series.natural (n+l.length)
  let vals := s.untab v (hlen.trans (Series.count_natural _).symm)
  refine ⟨vals,?_⟩
  rw [stripe_eq,← s.map_tab vals (fun x : ZMod p => numeral x.val),s.recover]
  have bit (b : Bool) : (fieldBit p b).val = b.toNat := by
    change ((b.toNat : ZMod p)).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    cases b <;> simp <;> omega
  simp [padded,v,List.map_map,Function.comp_def,bit]

variable {I : Type} {A : I → Type} {r : Regime I} {L : I → ℕ}
    (s : (i : I) → Series (A i)) (st : Station r s) (pad : I → ℕ) (hp : r.Has (tally ∘ pad))

noncomputable def stream {B : Type} [Codec B] (bits : (i : I) → A i → List B) :=
  stackRun s fun i a => send (bits i a)

include st in
theorem stream_alive (bits : (i : I) → A i → List Bool) (fit : ∀ i a, (bits i a).length ≤ L i) :
    Alive r (fun i => (s i).count) L (stream s bits) := by
  have size_row (bs : List Bool) : size bs = 2*bs.length+1 := by
    induction bs with
    | nil => rfl
    | cons b bs h => simp [h]; omega
  refine aliveData st _ 2 ?_ (fun _ => le_rfl)
  intro i a
  change size (bits i a) ≤ _
  rw [size_row]
  have := fit i a
  omega

end InterchangeBeadConvert

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single finite-control kernel for splitting a recursive request header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Staff
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

/-- The template specifies the radix and the number of parallel subfields. -/
noncomputable abbrev Spec := Tally × Tally

attribute [local fun_prop] Easy.append

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable class routing for a variable-radix leaf interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeaf

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress
  NearSquareRoot.InterchangeROMAddress

theorem select {A V : Type} [DecidableEq A] (s : Series A) (a : A) (v : A → List V) :
    (s.tab fun z => if z=a then v z else []).flatten = v a := by
  simpa only [Series.tab,s.complete a,ite_true, if_true] using select_aux a v s.explore s.nodup

theorem uniform {A V : Type} (s : Series A) (tag k : ℕ) (f : A → V) :
    Ribbon.read k (s.tab fun x => (tag,f x)) = if tag=k then s.tab f else [] := by
  by_cases e : tag=k <;> simp [Ribbon.read,Ribbon.keep,Series.tab,List.map_map,Function.comp_def,e]
  induction s.explore with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem no_lane {A V : Type} (s : Series A) (tag : A → ℕ) (val : A → V)
    (k : ℕ) (miss : ∀ a, tag a ≠ k) : Ribbon.read k (s.tab fun a => (tag a,val a)) = [] := by
  simp [Ribbon.read,Ribbon.keep,Series.tab,List.map_map,Function.comp_def,miss]

noncomputable def color {A : Type} (d : Series A) (x y : A) : ℕ :=
  Nat.pair (d.index x).val (d.index y).val

theorem color_inj {A : Type} (d : Series A) (x y u v : A) :
    color d x y = color d u v ↔ x=u ∧ y=v := by
  simp [color,Nat.pair_eq_pair,Fin.val_eq_val]

noncomputable abbrev ranks (D : ℕ) := (Series.natural D).cart (Series.natural D)

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing a selected recursive interchange controller

The open contract refers to the literal recursive parent. Its call clock sums
each occurrence in the child ledger once. A small child may retain a whole
parent row, while a full-volume child retains only its logarithmic header.
The fixed-point theorem certifies the very command whose code is generated.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeROMFrame

variable {I X : Type}

/-- Closed execution of the indicated command on all parked decks. -/
noncomputable def Certified (cmd : Cmd) (time space : X → ℕ) (input output : X → Tree) : Prop :=
  ∃ K : ℕ, ∀ x env deck base, DeckCap base deck →
    BoundedFits env cmd (pile 0 (input x) deck) (pile 0 (output x) deck)
      (K*(time x+1)) (base+K*(space x+1)) (K*(space x+1))

theorem Certified.on {cmd : Cmd} {t v : X → ℕ} {p q : X → Tree} (h : Certified cmd t v p q)
    (a : I → X) : Certified cmd (t ∘ a) (v ∘ a) (p ∘ a) (q ∘ a) := by
  obtain ⟨K,run⟩ := h
  exact ⟨K,fun i => run (a i)⟩

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end


