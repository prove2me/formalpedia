-- Prove2me | Definitions.hex_f1.hex_b6.Def_OAIQ684N003
-- name    : OAIQ684N003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:21:14.515334+00:00
-- url     : https://prove2.me/theorems/f1b6a2cb-50f6-5ed8-ad24-c15a7ee6714b
-- title:
--   Definitions bundle OAIQ684N003 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1025 declarations of OpenAI's Lean: 545 definitions, 20 inductive types or structures, 14 instances and 446 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.FixedCandidate.Calibrated`, `OAI.Computability.NearSquareRoot.FixedCandidate.Clocks`, `OAI.Computability.NearSquareRoot.FixedCandidate.RouteBound`, `OAI.Computability.NearSquareRoot.FixedCandidate.TransportKind`, `OAI.Computability.NearSquareRoot.FixedCandidate.TransportKind.all`, `OAI.Computability.NearSquareRoot.FixedCandidate.TransportKind.perRow`, `OAI.Computability.NearSquareRoot.FixedCandidate.arenaAt`, `OAI.Computability.NearSquareRoot.FixedCandidate.decodeParameter`, `OAI.Computability.NearSquareRoot.FixedCandidate.widthGuard`, `OAI.Computability.NearSquareRoot.FixedLayer.ticketIndex`, `OAI.Computability.NearSquareRoot.FixedPoint.PhaseAddress`, `OAI.Computability.NearSquareRoot.FlatAtlas.Code`, `OAI.Computability.NearSquareRoot.FlatAtlas.PackingList.pack`, `OAI.Computability.NearSquareRoot.FlatAtlas.allN`, `OAI.Computability.NearSquareRoot.FlatAtlas.boolCode`, `OAI.Computability.NearSquareRoot.FlatAtlas.capacity`, `OAI.Computability.NearSquareRoot.FlatAtlas.chart`, `OAI.Computability.NearSquareRoot.FlatAtlas.commonIdx`, `OAI.Computability.NearSquareRoot.FlatAtlas.diag`, `OAI.Computability.NearSquareRoot.FlatAtlas.edge`, `OAI.Computability.NearSquareRoot.FlatAtlas.finiteCode`, `OAI.Computability.NearSquareRoot.FlatAtlas.labelIdx`, `OAI.Computability.NearSquareRoot.FlatAtlas.localIdx`, `OAI.Computability.NearSquareRoot.FlatAtlas.mask`, `OAI.Computability.NearSquareRoot.FlatAtlas.maskIdx`, `OAI.Computability.NearSquareRoot.FlatAtlas.pivot`, `OAI.Computability.NearSquareRoot.FlatAtlas.prepareIdx`, `OAI.Computability.NearSquareRoot.FlatAtlas.product`, `OAI.Computability.NearSquareRoot.FlatAtlas.restrict`, `OAI.Computability.NearSquareRoot.FlatAtlas.shape`, `OAI.Computability.NearSquareRoot.FlatAtlas.sides`, `OAI.Computability.NearSquareRoot.FlatAtlas.union`, `OAI.Computability.NearSquareRoot.FlatAtlas.valid`, `OAI.Computability.NearSquareRoot.FlatWalshKernel.laneBits`, `OAI.Computability.NearSquareRoot.FlatWalshKernel.laneSlots`, `OAI.Computability.NearSquareRoot.FlatWalshKernel.slots`, `OAI.Computability.NearSquareRoot.FlatWalshWindow.bits`, `OAI.Computability.NearSquareRoot.FlatWalshWindow.embed`, `OAI.Computability.NearSquareRoot.FlatWalshWindow.middle`, `OAI.Computability.NearSquareRoot.FlatWalshWindow.pack` and 525 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeAffineStage`, `FiniteFourier_PrimeAuxiliarySlice`, `FiniteFourier_PrimeBitRectangles`, `FiniteFourier_PrimeClockProduct`, `FiniteFourier_PrimeClockShift`, `FiniteFourier_PrimeCommonCostPhase`, `FiniteFourier_PrimeCyclotomicPencil`, `FiniteFourier_PrimeCyclotomicRepair`, `FiniteFourier_PrimeEndpointBridgeCoordinates`, `FiniteFourier_PrimeEndpointDual`, `FiniteFourier_PrimeEndpointFactor`, `FiniteFourier_PrimeEndpointLabel`, `FiniteFourier_PrimeEndpointSplit`, `FiniteFourier_PrimeEndpointTransport`, `FiniteFourier_PrimeFixedWidth`, `FiniteFourier_PrimeMatrixRoot`, `FiniteFourier_PrimeOrdinaryPencil`, `FiniteFourier_PrimePencil`, `FiniteFourier_PrimePencilCoefficients`, `FiniteFourier_PrimePredictor`, `FiniteFourier_PrimeRectangleCharged`, `FiniteFourier_PrimeRectangleCounts`, `FiniteFourier_PrimeRectangleCrossCoordinates`, `FiniteFourier_PrimeRectangleGeometry`, `FiniteFourier_PrimeRectangleWeights`, `FiniteFourier_PrimeRepair`, `FiniteFourier_PrimeRepairProgram`, `FiniteFourier_PrimeRepairVandermonde`, `FiniteFourier_PrimeRoutingGram`, `FiniteFourier_PrimeRoutingPolynomial`, `FiniteFourier_PrimeStrictSaving`, `FiniteFourier_PrimeWindow`, `FiniteFourier_PrimeWindowHoeffding`, `FiniteFourier_PrimeWindowMean`, `FiniteFourier_PrimeWindowPencil`, `FiniteFourier_PrimeWindowRepair`, `FiniteFourier_PrimeWindowRows`, `FiniteFourier_PrimeWindowSize`, `FiniteFourier_PrimeWindowWidth`, `MinUncut_Search_RawRationalArithmetic`, `NearSquareRoot_FixedCandidateArenaRelease`, `NearSquareRoot_FixedCandidateInterface`, `NearSquareRoot_FixedCandidateThreshold`, `NearSquareRoot_FixedCandidateTupleCalibration`, `NearSquareRoot_FixedLayerPlan`, `NearSquareRoot_InterchangeBatch`, `NearSquareRoot_InterchangeBeadConvert`, `NearSquareRoot_InterchangeBeadThreshold`, `NearSquareRoot_InterchangeConfiguredBatch`, `NearSquareRoot_InterchangeEndpoint`, `NearSquareRoot_InterchangeEndpointBases`, `NearSquareRoot_InterchangeEndpointMatrix`, `NearSquareRoot_InterchangeFlatAtlas`, `NearSquareRoot_InterchangeFlatAtlasCheck`, `NearSquareRoot_InterchangeFlatAtlasPacking`, `NearSquareRoot_InterchangeFlatAtlasPrimrec`, `NearSquareRoot_InterchangeFlatAtlasTypes`, `NearSquareRoot_InterchangeFlatPackingList`, `NearSquareRoot_InterchangeGram`, `NearSquareRoot_InterchangeLabelBudget`, `NearSquareRoot_InterchangeLabelRectangles`, `NearSquareRoot_InterchangeLabels`, `NearSquareRoot_InterchangeLogSlack`, `NearSquareRoot_InterchangeMinorPacking`, `NearSquareRoot_InterchangeMinorVerifier`, `NearSquareRoot_InterchangeNumericMinor`, `NearSquareRoot_InterchangeOpcodeCodec`, `NearSquareRoot_InterchangeOpcodeCompute`, `NearSquareRoot_InterchangeOpcodeRat`, `NearSquareRoot_InterchangeOpcodeTypes`, `NearSquareRoot_InterchangeOuter`, `NearSquareRoot_InterchangeOuterSize`, `NearSquareRoot_InterchangePackedPencil`, `NearSquareRoot_InterchangePivot`, `NearSquareRoot_InterchangeROMAddressMajorant`, `NearSquareRoot_InterchangeROMBinaryBudget`, `NearSquareRoot_InterchangeROMBinaryHaloRip`, `NearSquareRoot_InterchangeROMBinaryWidth`, `NearSquareRoot_InterchangeROMFamily`, `NearSquareRoot_InterchangeROMLeaf`, `NearSquareRoot_InterchangeROMRepair`, `NearSquareRoot_InterchangeROMRepairCompiler`, `NearSquareRoot_InterchangeROMRepairFinite`, `NearSquareRoot_InterchangeROMRepairLower`, `NearSquareRoot_InterchangeROMRepairLowerSizes`, `NearSquareRoot_InterchangeROMRepairPR`, `NearSquareRoot_InterchangeROMRepairPRDecode`, `NearSquareRoot_InterchangeROMRepairPRMatrix`, `NearSquareRoot_InterchangeROMRepairPhysical`, `NearSquareRoot_InterchangeROMRepairReindex`, `NearSquareRoot_InterchangeROMStageMoves`, `NearSquareRoot_InterchangeROMStageRoles`, `NearSquareRoot_InterchangeROMStageVerify`, `NearSquareRoot_InterchangeROMStageVerifyImage`, `NearSquareRoot_InterchangeROMStageVerifyNodup`, `NearSquareRoot_InterchangeROMStageVerifyPayload`, `NearSquareRoot_InterchangeROMWordPrice`, `NearSquareRoot_InterchangeRank`, `NearSquareRoot_InterchangeRectangle`, `NearSquareRoot_InterchangeRecurrence`, `NearSquareRoot_InterchangeSlots`, `NearSquareRoot_InterchangeSplitCompose`, `NearSquareRoot_InterchangeStageConjugate`, `NearSquareRoot_InterchangeStageLayouts`, `NearSquareRoot_InterchangeStageLedger`, `NearSquareRoot_InterchangeStagePrepare`, `NearSquareRoot_InterchangeStageReserveWord`, `NearSquareRoot_InterchangeStageRoute`, `NearSquareRoot_InterchangeStageScript`, `NearSquareRoot_InterchangeStageScriptCost`, `NearSquareRoot_InterchangeStageTransport`, `NearSquareRoot_InterchangeStar`, `NearSquareRoot_InterchangeStarFactors`, `NearSquareRoot_InterchangeStarProduct`, `NearSquareRoot_InterchangeSupport`, `NearSquareRoot_InterchangeSwapSpectrum`, `NearSquareRoot_InterchangeTemplateCost`, `NearSquareRoot_InterchangeTemplateData`, `NearSquareRoot_InterchangeTemplateGeometry`, `NearSquareRoot_InterchangeTemplateMasks`, `NearSquareRoot_InterchangeTemplateSearch`, `NearSquareRoot_InterchangeTriangular`, `NearSquareRoot_KernelClock`, `NearSquareRoot_KernelComputableWidthCheck`, `NearSquareRoot_KernelEndpointCross`, `NearSquareRoot_KernelGeneratedRepair`, `NearSquareRoot_KernelPassCharged`, `NearSquareRoot_KernelPassHermite`, `NearSquareRoot_KernelPassRectBudget`, `NearSquareRoot_KernelPassRepairAssembly`, `NearSquareRoot_KernelPassSaving`, `NearSquareRoot_KernelPencilSearch`, `NearSquareRoot_KernelRepairBatch`, `NearSquareRoot_KernelRepairCoordinates`, `NearSquareRoot_KernelRepairSearch`, `NearSquareRoot_KernelScaleIndex`, `NearSquareRoot_KernelScaleLayout`, `NearSquareRoot_KernelScaleStream`, `NearSquareRoot_KernelSwapRepair`, `NearSquareRoot_KernelUniformBinaryTemplate`, `NearSquareRoot_PhysicalKernelProfiles`, `NearSquareRoot_PhysicalWalshBase`, `NearSquareRoot_PhysicalWalshBoundary`, `NearSquareRoot_PhysicalWalshCharges`, `NearSquareRoot_PhysicalWalshEffectiveHeaders`, `NearSquareRoot_PhysicalWalshGatherFinite`, `NearSquareRoot_PhysicalWalshGatherPermutation`, `NearSquareRoot_PhysicalWalshNodeEnvelope`, `NearSquareRoot_PhysicalWalshNodeXorBits`, `NearSquareRoot_PhysicalWalshOdd`, `NearSquareRoot_PhysicalWalshOddCoordinates`, `NearSquareRoot_PhysicalWalshPaddingCommand`, `NearSquareRoot_PhysicalWalshPaddingHeader`, `NearSquareRoot_PhysicalWalshPieceExecution`, `NearSquareRoot_PhysicalWalshPieceGeometry`, `NearSquareRoot_PhysicalWalshSelectedAt`, `NearSquareRoot_PhysicalWalshSequence`, `NearSquareRoot_PhysicalWalshSparseCutoff`, `NearSquareRoot_PhysicalWalshSparseSweep`, `NearSquareRoot_PrecisionEffectiveBudget`, `NearSquareRoot_PrecisionFlatWalshChildKernel`, `NearSquareRoot_PrecisionFlatWalshKernelAddress`, `NearSquareRoot_PrecisionFlatWalshWindowMatrix`, `NearSquareRoot_PrecisionFlatWalshWindowRows`, `NearSquareRoot_PrecisionLayers`, `NearSquareRoot_PrecisionMixedPass`, `NearSquareRoot_PrecisionPhaseStream`, `NearSquareRoot_PrecisionPlacedSlot`, `NearSquareRoot_PrecisionRecordAdjoint`, `NearSquareRoot_PrecisionSlotTable`, `NearSquareRoot_ProductMatrixLayers`, `NearSquareRoot_ProductReindex`, `NearSquareRoot_ScheduleArithmeticClocks`, `NearSquareRoot_ScheduleForever`, `NearSquareRoot_ScheduleGeneratorAlignRows`, `NearSquareRoot_ScheduleGeneratorAlphabetRows`, `NearSquareRoot_ScheduleGeneratorBounds`, `NearSquareRoot_ScheduleGeneratorCandidate`, `NearSquareRoot_ScheduleGeneratorCharacteristic`, `NearSquareRoot_ScheduleGeneratorCode`, `NearSquareRoot_ScheduleGeneratorCompactFormula`, `NearSquareRoot_ScheduleGeneratorExecution`, `NearSquareRoot_ScheduleGeneratorExpandFormula`, `NearSquareRoot_ScheduleGeneratorFunction`, `NearSquareRoot_ScheduleGeneratorIndexedRules`, `NearSquareRoot_ScheduleGeneratorInput`, `NearSquareRoot_ScheduleGeneratorOneHot`, `NearSquareRoot_ScheduleGeneratorPhase`, `NearSquareRoot_ScheduleGeneratorPhaseLists`, `NearSquareRoot_ScheduleGeneratorPhaseRead`, `NearSquareRoot_ScheduleGeneratorPhaseWork`, `NearSquareRoot_ScheduleGeneratorPublicRoute`, `NearSquareRoot_ScheduleGeneratorROM`, `NearSquareRoot_ScheduleGeneratorROMDigits`, `NearSquareRoot_ScheduleGeneratorROMPipeline`, `NearSquareRoot_ScheduleGeneratorStackFormula`, `NearSquareRoot_ScheduleGeneratorStage`, `NearSquareRoot_ScheduleGeneratorStagingOutput`, `NearSquareRoot_ScheduleGeneratorStagingReject`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRows`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRowsHeader`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRowsTable`, `NearSquareRoot_ScheduleGeneratorSyntaxAddress`, `NearSquareRoot_ScheduleGeneratorSyntaxNumbering`, `NearSquareRoot_ScheduleGeneratorSyntaxTransition`, `NearSquareRoot_ScheduleGeneratorTM2`, `NearSquareRoot_ScheduleInterpreterFrontier`, `NearSquareRoot_ScheduleInterpreterInit`, `NearSquareRoot_ScheduleInterpreterParallel`, `NearSquareRoot_ScheduleInterpreterReset`, `NearSquareRoot_ScheduleInterpreterSlotCommonBlank`, `NearSquareRoot_ScheduleInterpreterSlotInstallPhase`, `NearSquareRoot_ScheduleInterpreterSlotLayout`, `NearSquareRoot_ScheduleInterpreterSlotLift`, `NearSquareRoot_ScheduleInterpreterSlotTracks`, `NearSquareRoot_ScheduleMachine`, `NearSquareRoot_ScheduleProgramReindex`, `NearSquareRoot_ScheduleRoundExpose`, `NearSquareRoot_ScheduleStagingBank`, `NearSquareRoot_ScheduleStagingControl`, `NearSquareRoot_ScheduleStagingCopy`, `NearSquareRoot_ScheduleStagingCycle`, `NearSquareRoot_ScheduleStagingDigit`, `NearSquareRoot_ScheduleStagingOuter`, `NearSquareRoot_ScheduleStagingPorts`, `NearSquareRoot_ScheduleStagingProtection`, `NearSquareRoot_ScheduleStagingReset`, `NearSquareRoot_ScheduleStagingWidth`, `NearSquareRoot_SelectedCRTProcedure`, `NearSquareRoot_SynchronizedAuxiliaryLayout`, `NearSquareRoot_SynchronizedAxisProduct`, `NearSquareRoot_SynchronizedBatchPhaseRead`, `NearSquareRoot_SynchronizedBatchWord`, `NearSquareRoot_SynchronizedBatchWordSemantics`, `NearSquareRoot_SynchronizedBorrowedPass`, `NearSquareRoot_SynchronizedBorrowedPhases`, `NearSquareRoot_SynchronizedBorrowing`, `NearSquareRoot_SynchronizedBoxDecode`, `NearSquareRoot_SynchronizedBoxLayout`, `NearSquareRoot_SynchronizedComplement`, `NearSquareRoot_SynchronizedDilation`, `NearSquareRoot_SynchronizedFixedFields`, `NearSquareRoot_SynchronizedLowerProgram`, `NearSquareRoot_SynchronizedNorm`, `NearSquareRoot_SynchronizedPaddedChirp`, `NearSquareRoot_SynchronizedPermutationBudgetDispatch`, `NearSquareRoot_SynchronizedPrimitiveHalf`, `NearSquareRoot_SynchronizedRadix`, `NearSquareRoot_SynchronizedRestoration`, `NearSquareRoot_SynchronizedRestoreCircuit`, `NearSquareRoot_SynchronizedShortTransform`, `NearSquareRoot_SynchronizedSlotTable`, `NearSquareRoot_SynchronizedStageUnitary`, `NearSquareRoot_WalshPadding`, `NearSquareRoot_WalshPieces`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E003` and `Def_OAIQ684E004`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N009` and `OAIQ684N010`; the statements `OAI_Computability_NearSquareRoot_FixedPoint_phasePeak_on_box_q684`, `OAI_Computability_NearSquareRoot_FixedPoint_sqrtNumerator_error_q684` and `OAI_Computability_NearSquareRoot_SynchronizedPadding_occupied_injective_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedPoint_sqrtNumerator_error_q684`, `OAI_Computability_NearSquareRoot_ResidueFourier_scale_le_capacity_q684` and `OAI_Computability_NearSquareRoot_SynchronizedPadding_occupied_injective_q684`.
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
import Mathlib.Data.Nat.ModEq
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
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeClockProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Products around a cyclic clock -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Fin.NatCast

variable {R : Type*} {b : ℕ} [NeZero b]

/-- Starting at any clock position visits every label exactly once. -/
theorem prod_clock_shift [CommMonoid R] (v : Fin b → R) (r : Fin b) :
    ∏ k ∈ Finset.range b, v (r + (k : Fin b)) = ∏ t, v t := by
  rw [← Fin.prod_univ_eq_prod_range]
  simpa using Equiv.prod_comp (Equiv.addLeft r) v

/-- Multiplication by a `b`-th root of unity increments its clock exponent. -/
theorem pow_clock_succ [Monoid R] (ξ : R) (hξ : ξ ^ b = 1) (r : Fin b) :
    ξ ^ (r + 1 : Fin b).val = ξ * ξ ^ r.val := by
  rw [← pow_succ']
  have hmod : (r + 1 : Fin b).val = (r.val + 1) % b := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [hmod]
  conv_rhs => rw [← Nat.mod_add_div (r.val + 1) b, pow_add, pow_mul, hξ, one_pow, mul_one]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimePencilCoefficients
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def quantumBinom {K : Type*} [Semiring K] (q : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => q ^ (k + 1) * quantumBinom q n (k + 1) + quantumBinom q n k

section Semiring
variable {K : Type*} [Semiring K] (q : K)

@[simp] theorem quantumBinom_zero_right (n : ℕ) : quantumBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem quantumBinom_zero_succ (k : ℕ) : quantumBinom q 0 (k + 1) = 0 := rfl

theorem quantumBinom_succ_succ (n k : ℕ) : quantumBinom q (n + 1) (k + 1) =
    q ^ (k + 1) * quantumBinom q n (k + 1) + quantumBinom q n k := rfl

theorem quantumBinom_eq_zero_of_lt {n k : ℕ} (hk : n < k) : quantumBinom q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [quantumBinom_succ_succ, ih (show n < k + 1 by omega), ih (show n < k by omega)]

@[simp] theorem quantumBinom_self (n : ℕ) : quantumBinom q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [quantumBinom_succ_succ, quantumBinom_eq_zero_of_lt q (Nat.lt_succ_self n), ih]

end Semiring

section CommRing
variable {K : Type*} [CommRing K] (q : K)

/-- Ratio between adjacent Gaussian coefficients without division. -/
theorem quantumBinom_ratio (n k : ℕ) (hk : k ≤ n) :
    (q ^ (k + 1) - 1) * quantumBinom q n (k + 1) =
      (q ^ (n - k) - 1) * quantumBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k
      simp [quantumBinom_eq_zero_of_lt q (Nat.lt_succ_self (n + 1))]
    have hkn : k ≤ n := by omega
    cases k with
    | zero =>
      have h := ih 0 (Nat.zero_le n)
      simp only [zero_add, pow_one, Nat.sub_zero, quantumBinom_zero_right, mul_one] at h ⊢
      rw [quantumBinom_succ_succ, pow_one, quantumBinom_zero_right, pow_succ]
      linear_combination q * h
    | succ k =>
      have hl := ih (k + 1) hkn
      have hr := ih k (by omega)
      have hpow₁ : q ^ (k + 2) * q ^ (n - (k + 1)) = q ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow₂ : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [quantumBinom_succ_succ, Nat.succ_sub_succ_eq_sub]
      linear_combination q ^ (k + 2) * hl + hr +
        (hpow₁ - hpow₂) * quantumBinom q n (k + 1)

/-- Consecutive rows of the Gaussian binomial triangle satisfy a denominator-free identity. -/
theorem quantumBinom_mul_pred (n k : ℕ) (hk : k ≤ n) :
    (q ^ (k + 1) - 1) * quantumBinom q (n + 1) (k + 1) =
      (q ^ (n + 1) - 1) * quantumBinom q n k := by
  have hp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [quantumBinom_succ_succ]
  linear_combination q ^ (k + 1) * quantumBinom_ratio q n k hk + hp * quantumBinom q n k

end CommRing

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimePencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Potter's identity for the matrix pencil

Normal ordering at a central scalar `q` gives the Gaussian binomial expansion.
At a primitive root of order `b` its mixed terms vanish. The result applies to
matrices and to other associative algebras over the coefficient domain.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Expansion

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] {q : K} {U V : A}

theorem commuted_power (hVU : V * U = q • (U * V)) (k : ℕ) :
    V ^ k * U = q ^ k • (U * V ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ V, mul_assoc, hVU, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      smul_smul, ← mul_assoc, pow_succ q, mul_comm q, mul_assoc]

theorem collect_adjacent {M : Type*} [AddCommMonoid M] (n : ℕ) (a b c : ℕ → M)
    (h₀ : c 0 = a 0) (hs : ∀ k < n, c (k + 1) = a (k + 1) + b k)
    (hn : c (n + 1) = b n) :
    ∑ k ∈ Finset.range (n + 1), (a k + b k) = ∑ k ∈ Finset.range (n + 2), c k := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' a, Finset.sum_range_succ b,
    Finset.sum_range_succ c, Finset.sum_range_succ' c, h₀, hn,
    Finset.sum_congr rfl (fun k hk => hs k (Finset.mem_range.mp hk)), Finset.sum_add_distrib]
  abel

/-- Normal ordering when the reversed product picks up a scalar factor. -/
theorem quantumBinom_pow_add (hVU : V * U = q • (U * V)) (n : ℕ) :
    (U + V) ^ n = ∑ k ∈ Finset.range (n + 1),
      quantumBinom q n k • (U ^ (n - k) * V ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a k := (q ^ k * quantumBinom q n k) • (U ^ (n + 1 - k) * V ^ k)
    let b k := quantumBinom q n k • (U ^ (n - k) * V ^ (k + 1))
    let c k := quantumBinom q (n + 1) k • (U ^ (n + 1 - k) * V ^ k)
    rw [pow_succ, ih, Finset.sum_mul]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : n + 1 - k = n - k + 1 := by
          have := Finset.mem_range.mp hk
          omega
        dsimp [a, b]
        rw [mul_add, smul_mul_assoc, smul_mul_assoc, mul_assoc, commuted_power hVU,
          mul_smul_comm, smul_smul, ← mul_assoc, hk', pow_succ U, pow_succ V,
          mul_comm (quantumBinom q n k), mul_assoc (U ^ (n - k)) (V ^ k) V]
      _ = ∑ k ∈ Finset.range (n + 2), c k := by
        apply collect_adjacent
        · simp [a, c, quantumBinom_zero_right]
        · intro k _
          simp only [a, b, c, quantumBinom_succ_succ, Nat.add_sub_add_right, add_smul]
        · simp [b, c, quantumBinom_self]

end Expansion

variable {K A : Type*} [CommRing K] [Semiring A] [Algebra K A]
  {q : K} {b : ℕ}

/-- When the interior Gaussian coefficients vanish, only the two pure powers survive. -/
theorem potter_pow_add_of_vanishing (hb : 0 < b)
    (hmix : ∀ k, 0 < k → k < b → quantumBinom q b k = 0) {U V : A}
    (hVU : V * U = q • (U * V)) : (U + V) ^ b = U ^ b + V ^ b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [quantumBinom_pow_add hVU, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmixed : ∑ k ∈ Finset.range m,
      quantumBinom q (m + 1) (k + 1) • (U ^ ((m + 1) - (k + 1)) * V ^ (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [hmix (k + 1) (by omega) (by omega), zero_smul]
  simp only [Nat.add_sub_add_right] at hmixed
  simp [hmixed]

/-- In an ordered family where later terms quantum-commute past all earlier ones,
the power of the pencil equals the sum of the powers of the summands. -/
theorem potter_fin_sum_of_vanishing (hb : 0 < b)
    (hmix : ∀ k, 0 < k → k < b → quantumBinom q b k = 0) {h : ℕ} (T : Fin h → A)
    (hcomm : ∀ i j, i < j → T j * T i = q • (T i * T j)) :
    (∑ i, T i) ^ b = ∑ i, T i ^ b := by
  induction h with
  | zero => simp [zero_pow hb.ne']
  | succ n ih =>
    have hVU : T (Fin.last n) * (∑ i : Fin n, T i.castSucc) =
        q • ((∑ i : Fin n, T i.castSucc) * T (Fin.last n)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => hcomm _ _ i.castSucc_lt_last
    rw [Fin.sum_univ_castSucc T, potter_pow_add_of_vanishing hb hmix hVU, Fin.sum_univ_castSucc (fun i => T i ^ b)]
    rw [ih (fun i => T i.castSucc) (fun i j hij => hcomm _ _ hij)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeClockShift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def weightedMapMatrix {A : Type*} [DecidableEq A] (f : A → A) (w : A → R) : Matrix A A R :=
  fun x c => if x = f c then w c else 0

theorem weightedMapMatrix_mul {A : Type*} [Fintype A] [DecidableEq A]
    (f g : A → A) (w v : A → R) :
    weightedMapMatrix f w * weightedMapMatrix g v =
    weightedMapMatrix (f ∘ g) (fun c => w (g c) * v c) := by
  ext x c
  simp [weightedMapMatrix, Matrix.mul_apply, mul_ite, ite_mul]

theorem weightedMapMatrix_pow {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → A) (w : A → R) (n : ℕ) :
    weightedMapMatrix f w ^ n = weightedMapMatrix f^[n] (fun c => ∏ k ∈ range n, w (f^[k] c)) := by
  induction n with
  | zero => ext x c; by_cases hx : x = c <;> simp [weightedMapMatrix, hx]
  | succ n ih =>
    rw [pow_succ', ih, weightedMapMatrix_mul]
    rw [Function.iterate_succ']
    congr 1
    funext c
    rw [prod_range_succ, mul_comm]

theorem smul_weightedMapMatrix {A : Type*} [DecidableEq A] (f : A → A) (w : A → R) (s : R) :
    s • weightedMapMatrix f w = weightedMapMatrix f (fun c => s * w c) := by
  ext x c
  simp [weightedMapMatrix, mul_ite]

variable {b h : ℕ} [NeZero b]

noncomputable def advanceDigit (i : Fin h) (x : Fin h → Fin b) : Fin h → Fin b :=
  Function.update x i (x i + 1)

theorem advanceDigit_iterate (i : Fin h) (x : Fin h → Fin b) (k : ℕ) (a : Fin h) :
    ((advanceDigit i)^[k] x) a = if a = i then x i + (k : Fin b) else x a := by
  induction k generalizing a with
  | zero => by_cases ha : a = i <;> simp [ha]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases ha : a = i
    · subst a
      simp [advanceDigit, ih, add_assoc]
    · simp [advanceDigit, ih, ha]

noncomputable def clockPrefix (ξ : R) (i : Fin h) (x : Fin h → Fin b) : R :=
  ∏ k ∈ Iio i, ξ ^ (x k).val

/-- On the tensor product of `h` factors, apply clocks on the first `i`
digits and a weighted cyclic shift on digit `i`. -/
noncomputable def qClockTerm (ξ : R) (factors : Fin h → Fin b → R) (i : Fin h) :
    Matrix (Fin h → Fin b) (Fin h → Fin b) R :=
  weightedMapMatrix (advanceDigit i) (fun c => clockPrefix ξ i c * factors i (c i))

theorem clockPrefix_iterate (ξ : R) (i : Fin h) (x : Fin h → Fin b) (k : ℕ) :
    clockPrefix ξ i ((advanceDigit i)^[k] x) = clockPrefix ξ i x := by
  apply Finset.prod_congr rfl
  intro a ha
  simp [advanceDigit_iterate, (Finset.mem_Iio.mp ha).ne]

omit [NeZero b] in
theorem clockPrefix_period {ξ : R} (hξ : ξ ^ b = 1) (i : Fin h) (x : Fin h → Fin b) :
    clockPrefix ξ i x ^ b = 1 := by
  rw [clockPrefix, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro a _
  rw [← pow_mul, Nat.mul_comm, pow_mul, hξ, one_pow]

/-- After one full cycle of digit `i`, every row has accumulated the same product. -/
theorem qClockTerm_pow {ξ : R} (hξ : ξ ^ b = 1) (factors : Fin h → Fin b → R) (i : Fin h) :
    qClockTerm ξ factors i ^ b =
      (∏ t, factors i t) • (1 : Matrix (Fin h → Fin b) (Fin h → Fin b) R) := by
  have hstep : (advanceDigit (b := b) i)^[b] = id := by
    funext c a
    by_cases ha : a = i <;> simp [advanceDigit_iterate, ha]
  have hweights (c : Fin h → Fin b) :
      (∏ k ∈ range b, clockPrefix ξ i ((advanceDigit i)^[k] c) *
        factors i (((advanceDigit i)^[k] c) i)) = ∏ t, factors i t := by
    simp only [clockPrefix_iterate, advanceDigit_iterate, ite_true, if_true, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, clockPrefix_period hξ, one_mul]
    exact prod_clock_shift _ _
  rw [qClockTerm, weightedMapMatrix_pow, hstep]
  ext x c
  by_cases hx : x = c <;> simp [weightedMapMatrix, hx, hweights]

theorem advanceDigit_comm {i j : Fin h} (hij : i ≠ j) :
    advanceDigit (b := b) j ∘ advanceDigit i = advanceDigit i ∘ advanceDigit j := by
  funext c t
  by_cases hi : t = i <;> by_cases hj : t = j <;>
    simp [advanceDigit, Function.comp_apply, *, Ne.symm hij]

theorem clockPrefix_before (ξ : R) {i j : Fin h} (hij : i < j) (c : Fin h → Fin b) :
    clockPrefix ξ i (advanceDigit j c) = clockPrefix ξ i c := by
  apply prod_congr rfl
  intro k hk
  have hkj := (lt_trans (mem_Iio.mp hk) hij).ne
  simp [advanceDigit, hkj]

theorem clockPrefix_after {ξ : R} (hξ : ξ ^ b = 1) {i j : Fin h} (hij : i < j)
    (c : Fin h → Fin b) : clockPrefix ξ j (advanceDigit i c) = ξ * clockPrefix ξ j c := by
  have hw (k : Fin h) : ξ ^ ((advanceDigit i c) k).val =
      (if i = k then ξ else 1) * ξ ^ (c k).val := by
    by_cases hk : k = i
    · subst k
      simpa [advanceDigit] using pow_clock_succ ξ hξ (c i)
    · simp [advanceDigit, hk, Ne.symm hk]
  simp only [clockPrefix, hw, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq_of_mem _ i (fun _ => ξ) (mem_Iio.mpr hij)]

/-- A later shift commutes past an earlier shift with one factor of `ξ`. -/
theorem qClockTerm_comm {ξ : R} (hξ : ξ ^ b = 1) (factors : Fin h → Fin b → R)
    {i j : Fin h} (hij : i < j) :
    qClockTerm ξ factors j * qClockTerm ξ factors i =
      ξ • (qClockTerm ξ factors i * qClockTerm ξ factors j) := by
  rw [qClockTerm, qClockTerm, weightedMapMatrix_mul, weightedMapMatrix_mul,
    smul_weightedMapMatrix, advanceDigit_comm hij.ne]
  congr 1
  funext c
  rw [clockPrefix_before ξ hij, clockPrefix_after hξ hij]
  simp [advanceDigit, hij.ne, Ne.symm hij.ne]
  ring

/-- With scalar clocks and affine weights, every entry of the term remains affine. -/
theorem qClockTerm_affine {σ : Type*} (ξ : R) (f : Fin h → Fin b → MvPolynomial σ R)
    (hf : ∀ i j, (f i j).totalDegree ≤ 1) (i : Fin h) (x y : Fin h → Fin b) :
    ((qClockTerm (MvPolynomial.C ξ) f i) x y).totalDegree ≤ 1 := by
  classical
  have hc : clockPrefix (MvPolynomial.C ξ : MvPolynomial σ R) i y =
      MvPolynomial.C (clockPrefix ξ i y) := by simp [clockPrefix, map_prod, map_pow]
  by_cases he : x = advanceDigit i y
  · simp only [qClockTerm, weightedMapMatrix, he, hc]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf i (y i))
  · simp [qClockTerm, weightedMapMatrix, he]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimePredictor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev QueryPolynomial (ℓ m : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial (Fin m × ZMod ℓ) K

/-- The shifted count c in the manuscript, formed using the least residues. -/
noncomputable def shiftedCount (k β : Fin m → ZMod ℓ) : ℕ := ∑ j, (k j + β j).val

noncomputable def weightedDegree {σ : Type*} (P : PowerSeries (MvPolynomial σ K)) : Prop :=
  ∀ d, (PowerSeries.coeff d P).totalDegree ≤ d

theorem weightedDegree_mul {σ : Type*} {P Q : PowerSeries (MvPolynomial σ K)}
    (hP : weightedDegree P) (hQ : weightedDegree Q) : weightedDegree (P * Q) := by
  intro d
  rw [PowerSeries.coeff_mul]
  apply totalDegree_finsetSum_le
  intro ab hab
  exact (totalDegree_mul ..).trans <|
    (Nat.add_le_add (hP ab.1) (hQ ab.2)).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)

theorem weightedDegree_binomial {σ : Type*} (z : ℤ) :
    weightedDegree (PowerSeries.binomialSeries (MvPolynomial σ K) z) := by
  intro d
  rw [PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one]
  exact (totalDegree_C ((Ring.choose z d : ℤ) : K)).le.trans (Nat.zero_le d)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeMatrixRoot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix evaluation of a bounded-degree polynomial

The construction uses common-width blocks for a finite family of polynomials.
A block width is `b^h`, including width one when the family has no monomials.
Every block row is an independent input.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial Matrix
noncomputable section

/-- The polynomial matrix identity remains valid under arbitrary specialization.
The target ring may have zero divisors. -/
theorem specialize_matrix_root {A R I : Type*} [CommRing A] [CommRing R] [Fintype I] [DecidableEq I]
    (g : A →+* R) {L : Matrix I I A} {p : A} {b : ℕ} (hL : L ^ b = p • 1) :
    (L.map g) ^ b = g p • 1 := by
  rw [← Matrix.map_pow, hL]
  ext i j
  by_cases hij : i = j <;> simp [hij]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeAffineStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem affine_expansion {σ K : Type*} [CommRing K] [Fintype σ] (p : MvPolynomial σ K)
    (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ a, C (p.coeff (Finsupp.single a 1)) * X a := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp [coeff_sum, coeff_C_mul, coeff_X]
  by_cases hsingle : ∃ i, d = Finsupp.single i 1
  · obtain ⟨a,rfl⟩ := hsingle
    simp [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, mul_ite, Ne.symm hd]
  · have hcoeff : p.coeff d = 0 := by
      apply notMem_support_iff.mp
      intro hm
      have hdeg := (le_totalDegree hm).trans hp
      have hpos : d.degree ≠ 0 := fun he => hd ((Finsupp.degree_eq_zero_iff d).mp he)
      exact hsingle ((Finsupp.sum_eq_one_iff d).mp (by
        change d.sum (fun _ k => k) ≠ 0 at hpos
        omega))
    have hne (a : σ) : Finsupp.single a 1 ≠ d := fun h => hsingle ⟨a, h.symm⟩
    simp [coeff_sum, coeff_C_mul, coeff_X, hcoeff, Ne.symm hd, hne]

/-- Every polynomial matrix with affine entries is the same fixed scalar
pencil at every assignment of the variables. -/
theorem affinePencil_coefficients {I σ K : Type*} [CommRing K] [Fintype σ]
    (L : Matrix I I (MvPolynomial σ K)) (hL : ∀ x y, (L x y).totalDegree ≤ 1) :
    ∃ (A₀ : Matrix I I K) (A : σ → Matrix I I K), ∀ q : σ → K,
      L.map (eval q) = A₀ + ∑ a, q a • A a := by
  let A₀ : Matrix I I K := fun i j => (L i j).coeff 0
  let A : σ → Matrix I I K := fun a i j => (L i j).coeff (Finsupp.single a 1)
  refine ⟨A₀, A, fun q => ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  have h := congrArg (eval q) (affine_expansion (L i j) (hL i j))
  change eval q (L i j) = (L i j).coeff 0 + ∑ a, q a * (L i j).coeff (Finsupp.single a 1)
  simpa [mul_comm] using h

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeAuxiliarySlice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def auxiliarySlice (e : E ≃ₗ[K] K × A) (H : Submodule K E) (h : ∀ x ∈ H, (e x).1 = 0) :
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
noncomputable def chart : (H × (K × S.C)) ≃ₗ[K] E :=
  (LinearEquiv.prodAssoc K H K S.C).symm ≪≫ₗ
    ((LinearEquiv.prodComm K H K).prodCongr (LinearEquiv.refl K S.C)) ≪≫ₗ
    (LinearEquiv.prodAssoc K K H S.C) ≪≫ₗ
    ((LinearEquiv.refl K K).prodCongr S.split) ≪≫ₗ e.symm

theorem chart_apply (u : H) (k : K) (c : S.C) :
    S.chart (u, (k, c)) = e.symm (k, S.split (u, c)) := rfl

@[simp] theorem chart_zero (u : H) : S.chart (u, 0) = u := by
  rw [show (0 : K × S.C) = (0, 0) from rfl, S.chart_apply, S.split_zero]
  apply e.symm_apply_eq.mpr
  exact Prod.ext (S.axis_zero u).symm rfl

end AuxiliarySlice
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRoutingGram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev Match (L q : ℕ) := Unit ⊕ Fin L × Fin q

noncomputable def matchWeight (ℓ L q : ℕ) : Match L q → ZMod ℓ
  | .inl _ => L
  | .inr _ => -1

noncomputable abbrev GramIndex (ℓ L q : ℕ) := Unit ⊕ (Fin (ℓ-1) → Match L q)

noncomputable def gramWeight (ℓ L q : ℕ) : GramIndex ℓ L q → ZMod ℓ
  | .inl _ => 1
  | .inr t => -(∏ i, matchWeight ℓ L q (t i))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeBitRectangles
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev BitCuts (L b : ℕ) := Fin L → Option (Fin b)

variable {L b : ℕ}

/-- The number of positions cutting at a first differing bit. -/
noncomputable def bitCutDistance (c : BitCuts L b) : ℕ := ∑ i, if c i = none then 0 else 1

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonCostPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev PrimeCommonPair (ℓ f D : ℕ) :=
  (Fin f → Fin D → ZMod ℓ) × (Fin f → Fin D → ZMod ℓ)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCyclotomicPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clock pencils over prime-power root extensions

In a finite free coefficient algebra the ring may have zero divisors.
The differences of powers of the new root are units, which suffices for
both Fourier orthogonality and cancellation in the Gaussian binomial identity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {ξ : R} {b : ℕ}

/-- The Gaussian coefficients vanish in the interior even when the coefficient
ring has zero divisors, provided the differences of powers are units. -/
theorem quantumBinom_eq_zero_of_units (hpow : ξ ^ b = 1)
    (hunit : ∀ k, 0 < k → k < b → IsUnit (ξ ^ k - 1)) {k : ℕ} (hk : 0 < k) (hlt : k < b) :
    quantumBinom ξ b k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  apply (hunit _ hk hlt).mul_right_inj.mp
  simpa only [hpow, sub_self, zero_mul, mul_zero] using quantumBinom_mul_pred ξ n k (by omega)

/-- The affine clock pencil over any coefficient ring carrying these roots. -/
theorem qClock_sum_pow_of_units [NeZero b] {h : ℕ} (hpow : ξ ^ b = 1)
    (hunit : ∀ k, 0 < k → k < b → IsUnit (ξ ^ k - 1)) (factors : Fin h → Fin b → R) :
    (∑ i, qClockTerm ξ factors i) ^ b =
      (∑ i, ∏ t, factors i t) • (1 : Matrix (Fin h → Fin b) (Fin h → Fin b) R) := by
  rw [potter_fin_sum_of_vanishing (NeZero.pos b) (fun _ => quantumBinom_eq_zero_of_units hpow hunit)
    _ (fun i j hij => qClockTerm_comm hpow factors hij)]
  simp only [qClockTerm_pow hpow, Finset.sum_smul]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowMean
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mean of a uniformly shifted residue digit -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MeasureTheory ProbabilityTheory

/-- Translating a uniform residue digit preserves its mean representative. -/
theorem integral_shiftedDigit {ℓ : ℕ} [NeZero ℓ] (k : ZMod ℓ) :
    (∫ x, ((k + x).val : ℝ) ∂uniformOn (Set.univ : Set (ZMod ℓ))) = ((ℓ : ℝ) - 1) / 2 := by
  rw [integral_fintype .of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, one_div, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]
  have shift := Equiv.sum_comp (Equiv.addLeft k) (fun x : ZMod ℓ => (x.val : ℝ))
  change (ℓ : ℝ)⁻¹ * (∑ x : ZMod ℓ, ((Equiv.addLeft k x).val : ℝ)) = _
  rw [shift]
  cases ℓ with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), (i.val : ℝ)) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
    have hsum := Finset.sum_range_id_mul_two (n + 1)
    simp only [Nat.add_sub_cancel] at hsum
    have hreal : (∑ i ∈ Finset.range (n + 1), (i : ℝ)) * 2 = ((n : ℝ) + 1) * n := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    push_cast
    field_simp
    linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowHoeffding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def uniformShiftMeasure (ℓ m : ℕ) [NeZero ℓ] : Measure (Fin m → ZMod ℓ) :=
  Measure.pi fun _ => uniformOn Set.univ

noncomputable instance instIsProbabilityMeasureForallFinZModUniformShiftMeasure (ℓ m : ℕ) [NeZero ℓ] : IsProbabilityMeasure (uniformShiftMeasure ℓ m) := by
  unfold uniformShiftMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

variable {ℓ m : ℕ} [NeZero ℓ]

/-- Two-sided Hoeffding bound for the sum of the shifted least representatives. -/
theorem shiftedCount_tail (k : Fin m → ZMod ℓ)
    {B : ℝ} (hB : 0 ≤ B) :
    (uniformShiftMeasure ℓ m).real {β |
      B ≤ |(∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2|} ≤
      2 * Real.exp (-2 * B ^ 2 / ((m : ℝ) * ((ℓ : ℝ) - 1) ^ 2)) := by
  let μ := uniformShiftMeasure ℓ m
  let Y (j : Fin m) (z : ZMod ℓ) : ℝ := (k j + z).val
  let X (j : Fin m) (z : ZMod ℓ) : ℝ := Y j z - ((ℓ : ℝ) - 1) / 2
  let c : ℝ≥0 := (‖(ℓ : ℝ) - 1‖₊ / 2) ^ 2
  have h : ∀ j : Fin m, HasSubgaussianMGF (fun β : Fin m → ZMod ℓ => X j (β j)) c μ := by
    intro j
    have hy (z : ZMod ℓ) : Y j z ∈ Set.Icc 0 ((ℓ : ℝ) - 1) := by
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hz : (k j + z).val + 1 ≤ ℓ := (k j + z).val_lt
      change ((k j + z).val : ℝ) ≤ _
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hz)
    have hg := hasSubgaussianMGF_of_mem_Icc
      (μ := uniformOn Set.univ) (measurable_of_finite (Y j)).aemeasurable
      (ae_of_all _ hy)
    change HasSubgaussianMGF (X j ∘ (fun β : Fin m → ZMod ℓ => β j)) c (Measure.pi fun _ => uniformOn Set.univ)
    apply HasSubgaussianMGF.of_map (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval (fun _ : Fin m => uniformOn (Set.univ : Set (ZMod ℓ))) j).map_eq]
    simpa only [sub_zero, X, integral_shiftedDigit (k j), Y, c] using hg
  have hind : iIndepFun (fun (j : Fin m) (β : Fin m → ZMod ℓ) => X j (β j)) μ :=
    iIndepFun_pi (μ := fun _ : Fin m => uniformOn (Set.univ : Set (ZMod ℓ)))
      (fun i => (measurable_of_finite (X i)).aemeasurable)
  let T (β : Fin m → ZMod ℓ) := ∑ j, X j (β j)
  have hsum : HasSubgaussianMGF T (∑ _ : Fin m, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => h i)
  have ht (β) : T β = (∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
    simp [T, X, Y, Finset.sum_sub_distrib, mul_div_assoc]
  have hset : {β | B ≤ |(∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2|} =
      {β | B ≤ T β} ∪ {β | B ≤ (-T) β} := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_union, ← ht, Pi.neg_apply, le_abs]
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  have he : -B ^ 2 / (2 * ((∑ _ : Fin m, c : ℝ≥0) : ℝ)) =
      -2 * B ^ 2 / ((m : ℝ) * ((ℓ : ℝ) - 1) ^ 2) := by
    have hd : 2 * ((∑ _ : Fin m, c : ℝ≥0) : ℝ) =
        ((m : ℝ) * ((ℓ : ℝ) - 1) ^ 2) / 2 := by
      simp [c, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hℓ)]
      ring
    rw [hd, div_div_eq_mul_div]
    ring
  rw [hset]
  apply (measureReal_union_le _ _).trans
  have hp := hsum.measure_ge_le hB
  have hn := hsum.neg.measure_ge_le hB
  rw [he] at hp hn
  linarith

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowSize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def repairWindowR (m : ℕ) : ℕ := Nat.clog 2 (2 * m)

/-- The integer radius used for the shifted count. -/
noncomputable def repairWindowRadius (ℓ m : ℕ) : ℕ :=
  (ℓ - 1) * ⌈Real.sqrt (2 * (m : ℝ) * repairWindowR m)⌉₊

/-- The exponential bound at the manuscript's rounded radius is at most `1/(2m³)`. -/
theorem repairWindow_exp_le {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    2 * Real.exp (-2 * (repairWindowRadius ℓ m : ℝ) ^ 2 / (m * ((ℓ : ℝ) - 1) ^ 2)) ≤
      1 / (2 * (m : ℝ) ^ 3) := by
  let r := repairWindowR m
  let d : ℝ := (ℓ : ℝ) - 1
  let c : ℕ := ⌈Real.sqrt (2 * (m : ℝ) * r)⌉₊
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < (ℓ : ℤ) - 1)
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hradius : (repairWindowRadius ℓ m : ℝ) = d * c := by
    rw [repairWindowRadius, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hr : 0 ≤ 2 * (m : ℝ) * r := by positivity
  have hs : 2 * (m : ℝ) * r ≤ (c : ℝ) ^ 2 := by
    calc
      _ = Real.sqrt (2 * (m : ℝ) * r) ^ 2 := (Real.sq_sqrt hr).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _
  have he : -2 * (repairWindowRadius ℓ m : ℝ) ^ 2 / (m * d ^ 2) ≤ -4 * r := by
    apply (div_le_iff₀ (mul_pos hm₀ (sq_pos_of_pos hd))).mpr
    rw [hradius]
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg d)]
  have hc : 2 * (m : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * m)
  have he₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : 2 * (m : ℝ) ≤ Real.exp r := by
    calc
      _ ≤ (2 : ℝ) ^ r := hc
      _ ≤ Real.exp 1 ^ r := pow_le_pow_left₀ (by norm_num) he₂ _
      _ = Real.exp r := by rw [← Real.exp_nat_mul]; simp
  have he₄ : Real.exp (-4 * r) = (Real.exp r ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    norm_num
  calc
    _ ≤ 2 * Real.exp (-4 * r) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = 2 / (Real.exp r) ^ 4 := by rw [he₄, div_eq_mul_inv]
    _ ≤ 2 / (2 * (m : ℝ)) ^ 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hpow _
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ) - 1 by exact_mod_cast (by omega : 0 ≤ (m : ℤ) - 1))
        (pow_nonneg hm₀.le 3), pow_nonneg hm₀.le 3]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindow
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def repairWindowMean (ℓ m : ℕ) : ℝ := (m : ℝ) * ((ℓ : ℝ) - 1) / 2

/-- Lower endpoint `⌊μ - B⌋` of the count window. -/
noncomputable def repairWindowLower (ℓ m : ℕ) : ℤ := ⌊repairWindowMean ℓ m - repairWindowRadius ℓ m⌋

/-- Upper endpoint `⌈μ + B⌉` of the count window. -/
noncomputable def repairWindowUpper (ℓ m : ℕ) : ℤ := ⌈repairWindowMean ℓ m + repairWindowRadius ℓ m⌉

/-- The degree allowance for interpolation on all integer counts in the window. -/
noncomputable def repairWindowDegree (ℓ m : ℕ) : ℕ :=
  (repairWindowUpper ℓ m - repairWindowLower ℓ m).toNat

theorem repairWindowLower_add_degree (ℓ m : ℕ) :
    repairWindowLower ℓ m + repairWindowDegree ℓ m = repairWindowUpper ℓ m := by
  have h := Int.floor_le_ceil (repairWindowMean ℓ m)
  simp only [repairWindowDegree, repairWindowLower, repairWindowUpper,
    Int.floor_sub_natCast, Int.ceil_add_natCast]
  omega

theorem repairWindowDegree_le (ℓ m : ℕ) : repairWindowDegree ℓ m ≤ 2 * repairWindowRadius ℓ m + 1 := by
  have h := Int.ceil_le_floor_add_one (repairWindowMean ℓ m)
  simp only [repairWindowDegree, repairWindowLower, repairWindowUpper,
    Int.floor_sub_natCast, Int.ceil_add_natCast]
  omega

/-- Shifts for which the predictor's integer count misses its interpolation interval. -/
noncomputable def exceptionalShifts {ℓ m : ℕ} [NeZero ℓ] (k : Fin m → ZMod ℓ) : Finset (Fin m → ZMod ℓ) :=
  Finset.univ.filter fun β =>
    (shiftedCount k β : ℤ) ∉ Set.Icc (repairWindowLower ℓ m) (repairWindowUpper ℓ m)

theorem uniformShiftMeasure_finset {ℓ m : ℕ} [NeZero ℓ] (s : Finset (Fin m → ZMod ℓ)) :
    (uniformShiftMeasure ℓ m).real (s : Set (Fin m → ZMod ℓ)) =
      (s.card : ℝ) / (ℓ : ℝ) ^ m := by
  rw [uniformShiftMeasure, ← uniformOn_pi, Set.pi_univ, Measure.real,
    uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  simp [ZMod.card]

/-- Rounding the endpoints outwards can only decrease the number of exceptional shifts. -/
theorem exceptionalShifts_subset_tail {ℓ m : ℕ} [NeZero ℓ] (k : Fin m → ZMod ℓ) :
    (exceptionalShifts k : Set (Fin m → ZMod ℓ)) ⊆ {β |
      (repairWindowRadius ℓ m : ℝ) ≤
        |(∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2|} := by
  intro β hβ
  have hb : (shiftedCount k β : ℤ) < repairWindowLower ℓ m ∨
      repairWindowUpper ℓ m < (shiftedCount k β : ℤ) := by
    have hnot : ¬ (repairWindowLower ℓ m ≤ (shiftedCount k β : ℤ) ∧
        (shiftedCount k β : ℤ) ≤ repairWindowUpper ℓ m) := (Finset.mem_filter.mp hβ).2
    omega
  have hc : (shiftedCount k β : ℝ) = ∑ j, ((k j + β j).val : ℝ) := by
    simp [shiftedCount]
  change (repairWindowRadius ℓ m : ℝ) ≤ |(∑ j, ((k j + β j).val : ℝ)) - repairWindowMean ℓ m|
  rw [← hc, le_abs]
  rcases hb with hl | hr
  · right
    have h₁ : (shiftedCount k β : ℝ) < (repairWindowLower ℓ m : ℝ) := by exact_mod_cast hl
    unfold repairWindowLower at h₁
    linarith [Int.floor_le (repairWindowMean ℓ m - repairWindowRadius ℓ m)]
  · left
    have h₁ : (repairWindowUpper ℓ m : ℝ) < (shiftedCount k β : ℝ) := by exact_mod_cast hr
    unfold repairWindowUpper at h₁
    linarith [Int.le_ceil (repairWindowMean ℓ m + repairWindowRadius ℓ m)]

/-- At every frequency at most `ℓ^m/(2m³)` shifts miss the rounded count window. -/
theorem exceptionalShifts_card_le {ℓ m : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (k : Fin m → ZMod ℓ) : (exceptionalShifts k).card ≤ ℓ ^ m / (2 * m ^ 3) := by
  have htail := shiftedCount_tail k (B := (repairWindowRadius ℓ m : ℝ)) (Nat.cast_nonneg _)
  have hprob := (measureReal_mono (μ := uniformShiftMeasure ℓ m)
    (exceptionalShifts_subset_tail k)).trans (htail.trans (repairWindow_exp_le hℓ hm))
  rw [uniformShiftMeasure_finset] at hprob
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hℓ₀ : 0 < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hc := (div_le_div_iff₀ (pow_pos hℓ₀ m) (show 0 < 2 * (m : ℝ) ^ 3 by positivity)).mp hprob
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * m ^ 3)).2
  exact_mod_cast (show ((exceptionalShifts k).card : ℝ) * (2 * m ^ 3) ≤ (ℓ : ℝ) ^ m by
    simpa only [one_mul] using hc)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def exceptionalShiftRows (k : Fin m → ZMod ℓ) (B : ℕ) :
    Finset ((Fin m → ZMod ℓ) × Fin B) :=
  exceptionalShifts k ×ˢ Finset.univ

@[simp] theorem mem_exceptionalShiftRows (k : Fin m → ZMod ℓ) {B : ℕ}
    (r : (Fin m → ZMod ℓ) × Fin B) :
    r ∈ exceptionalShiftRows k B ↔
      (shiftedCount k r.1 : ℤ) ∉ Set.Icc (repairWindowLower ℓ m) (repairWindowUpper ℓ m) := by
  simp [exceptionalShiftRows, exceptionalShifts]

/-- Repetition preserves the bound on the exceptional fraction. -/
theorem exceptionalShiftRows_card_le (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (k : Fin m → ZMod ℓ) (B : ℕ) :
    (exceptionalShiftRows k B).card ≤ (ℓ ^ m * B) / (2 * m ^ 3) := by
  have hpos : 0 < 2 * m ^ 3 := by positivity
  have h := (Nat.le_div_iff_mul_le hpos).mp (exceptionalShifts_card_le hℓ hm k)
  apply (Nat.le_div_iff_mul_le hpos).mpr
  simpa [exceptionalShiftRows, Nat.mul_right_comm] using Nat.mul_le_mul_right B h

/-- Number the shift-repetition pairs by consecutive indices. -/
noncomputable def shiftRowEquivFin (ℓ m B : ℕ) [NeZero ℓ] :
    ((Fin m → ZMod ℓ) × Fin B) ≃ Fin (ℓ ^ m * B) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card])

/-- The exceptional set in the consecutive numbering of the repair rows. -/
noncomputable def exceptionalShiftRowIndices (k : Fin m → ZMod ℓ) (B : ℕ) : Finset (Fin (ℓ ^ m * B)) :=
  (exceptionalShiftRows k B).map (shiftRowEquivFin ℓ m B).toEmbedding

@[simp] theorem mem_exceptionalShiftRowIndices (k : Fin m → ZMod ℓ) {B : ℕ}
    (i : Fin (ℓ ^ m * B)) :
    i ∈ exceptionalShiftRowIndices k B ↔
      (shiftedCount k ((shiftRowEquivFin ℓ m B).symm i).1 : ℤ) ∉
        Set.Icc (repairWindowLower ℓ m) (repairWindowUpper ℓ m) := by
  rw [exceptionalShiftRowIndices, Finset.mem_map_equiv, mem_exceptionalShiftRows]

theorem exceptionalShiftRowIndices_card_le (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (k : Fin m → ZMod ℓ) (B : ℕ) :
    (exceptionalShiftRowIndices k B).card ≤ (ℓ ^ m * B) / (2 * m ^ 3) := by
  simpa [exceptionalShiftRowIndices] using exceptionalShiftRows_card_le hℓ hm k B

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def clockShiftRowEquivFin (ℓ m b h : ℕ) [NeZero ℓ] :
    ((Fin m → ZMod ℓ) × (Fin h → Fin b)) ≃ Fin (ℓ ^ m * b ^ h) :=
  let clock : (Fin h → Fin b) ≃ Fin (b ^ h) := Fintype.equivFinOfCardEq (by simp)
  ((Equiv.refl _).prodCongr clock).trans (shiftRowEquivFin ℓ m (b ^ h))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeOrdinaryPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def queryPencilStage (x : Fin (ℓ ^ m * b ^ h) → V) (i : Fin (ℓ ^ m * b ^ h)) : V :=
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRepairVandermonde
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def repairCheck (ρ : Fin W → R) (s : ℕ) : Matrix (Fin s) (Fin W) R :=
  fun t u => ρ u ^ t.val

/-- Any selection of at most `s` columns has a left inverse when differences
of distinct nodes are units. The first `j` checks already recover the `j` columns. -/
theorem repairCheck_leftInverse (ρ : Fin W → R)
    (hρ : Pairwise (fun u v => IsUnit (ρ u - ρ v))) (hjs : j ≤ s) (e : Fin j ↪ Fin W) :
    ∃ L : Matrix (Fin j) (Fin s) R, L * (repairCheck ρ s).submatrix id e = 1 := by
  let V := (Matrix.vandermonde (fun i => ρ (e i)))ᵀ
  let P : Matrix (Fin j) (Fin s) R := fun i t => if i.castLE hjs = t then 1 else 0
  have hV : IsUnit V.det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, IsUnit.prod_univ_iff]
    intro i
    apply IsUnit.prod_iff.mpr
    intro k hk
    exact hρ (e.injective.ne (Finset.mem_Ioi.mp hk).ne')
  have hP : P * (repairCheck ρ s).submatrix id e = V := by
    ext i u
    rw [Matrix.mul_apply]
    simp [P, V, Matrix.submatrix, repairCheck, ite_mul, Matrix.vandermonde_apply]
  exact ⟨V⁻¹ * P, by rw [Matrix.mul_assoc, hP, Matrix.nonsing_inv_mul _ hV]⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def hermiteFilter (ℓ : ℕ) (u : R) : R[X] := X - C u * (X ^ (ℓ+1) - X)

/-- At every ℓ-th root of unity the Hermite filter agrees with the constant
`z` modulo the square of `X - z`. This also holds in positive characteristic
and over rings with zero divisors. -/
theorem hermiteFilter_factor (ℓ : ℕ) {u z : R} (hu : u * (ℓ : R) = 1) (hz : z ^ ℓ = 1) :
    ∃ D : R[X], hermiteFilter ℓ u - C z = (X - C z)^2 * D := by
  let p := hermiteFilter ℓ u - C z
  have hv : p.eval z = 0 := by simp [p, hermiteFilter, pow_succ, hz]
  have hd : p.derivative.eval z = 0 := by
    simp [p, hermiteFilter, derivative_X_pow_succ, hz, hu]
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hv : X - C z ∣ p)
  have he := congrArg (fun f : R[X] => f.derivative.eval z) hQ
  have hroot : Q.eval z = 0 := by simpa [hd, derivative_mul] using he.symm
  obtain ⟨D, hD⟩ := (dvd_iff_isRoot.mpr hroot : X - C z ∣ Q)
  exact ⟨D, hQ.trans (by rw [hD]; ring)⟩

/-- The two input and output blocks of the frequency table each have `s` rows.
The inverse of the restricted checks is `L`; its transpose encodes the correction. -/
noncomputable def hermiteRepairTable {j s : ℕ} (L : Matrix (Fin j) (Fin s) R) (d : Fin j → R) (z : R) :
    ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)) :=
  let decode := (Lᵀ.mulVecLin).comp <| (diagonal d).mulVecLin.comp <|
    L.mulVecLin.comp (LinearMap.fst R _ _ - z • LinearMap.snd R _ _)
  decode.prod (z • decode)

theorem restrictedSyndrome {W s j : ℕ} (H : Matrix (Fin s) (Fin W) R)
    (e : Fin j ↪ Fin W) (x p : Fin W → R) (z : R) (hsupp : ∀ i ∉ Set.range e, p i = z) :
    H *ᵥ (p * x) - z • H *ᵥ x =
      (H.submatrix id e) *ᵥ (fun i => (p (e i) - z) * x (e i)) := by
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  funext t
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro i hi
    change H t i * (p i * x i - z * x i) = 0
    rw [hsupp i hi, sub_self, mul_zero]
  · intro i
    change H t (e i) * ((p (e i) - z) * x (e i)) = H t (e i) * (p (e i) * x (e i) - z * x (e i))
    ring

/-- The manuscript's full-rate repair identity, with an explicit table independent
of the input. The two blocks are requested once. Evaluation of the filter uses
the first and `(ℓ+1)`-st powers of the predictor; the term `p i * Z i` uses another call. -/
theorem exists_hermiteRepairTable {W s j ℓ : ℕ} {u z : R} (hu : u * (ℓ : R) = 1)
    (hz : z ^ ℓ = 1) (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) (e : Fin j ↪ Fin W)
    (L : Matrix (Fin j) (Fin s) R) (hL : L * H.submatrix id e = 1)
    (hsupp : ∀ i ∉ Set.range e, p i = z) :
    ∃ T : ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)),
      ∀ (x : Fin W → R) (i : Fin W),
        let t := T (H *ᵥ (p * x), H *ᵥ x)
        let Z := Hᵀ *ᵥ t.1
        let FZ := Hᵀ *ᵥ t.2
        (p i - u * (p i ^ (ℓ + 1) - p i)) * x i - p i * Z i + FZ i = z * x i := by
  classical
  obtain ⟨D, hD⟩ := hermiteFilter_factor ℓ hu hz
  let d := fun i => D.eval (p (e i))
  refine ⟨hermiteRepairTable L d z, ?_⟩
  intro x i
  let err := fun k => (p (e k) - z) * x (e k)
  let a := Lᵀ *ᵥ diagonal d *ᵥ L *ᵥ (H *ᵥ (p * x) - z • H *ᵥ x)
  change _ - p i * (Hᵀ *ᵥ a) i + (Hᵀ *ᵥ (z • a)) i = _
  rw [Matrix.mulVec_smul]
  change _ - p i * (Hᵀ *ᵥ a) i + z * (Hᵀ *ᵥ a) i = _
  have hg (y : R) : y - u * (y ^ (ℓ + 1) - y) - z = (y-z)^2 * D.eval y := by
    simpa [hermiteFilter] using congrArg (Polynomial.eval y) hD
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hi
    have hleft : L *ᵥ (H *ᵥ (p*x) - z • H *ᵥ x) = err := by
      rw [restrictedSyndrome H e x p z hsupp, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    have hright : (H.submatrix id e)ᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    have hZ : (Hᵀ *ᵥ a) (e k) = D.eval (p (e k)) * ((p (e k) - z) * x (e k)) := by
      change ((H.submatrix id e)ᵀ *ᵥ a) k = _
      dsimp only [a]
      rw [hleft, Matrix.mulVec_mulVec, hright, Matrix.one_mulVec, Matrix.mulVec_diagonal]
    rw [hZ]
    linear_combination (x (e k)) * hg (p (e k))
  · rw [hsupp i hi, pow_succ, hz]
    ring

/-- The full-rate Hermite repair tables at all frequencies, using a common matrix
of Vandermonde checks. The number of rows of each table block is the uniform
exception bound, including the case of zero exceptions. -/
theorem exists_fullRateHermiteRepair {ν : Type*} {W s ℓ : ℕ} (ρ : Fin W → R)
    (hρ : Pairwise fun i j => IsUnit (ρ i - ρ j)) {u : R} (hu : u * (ℓ : R) = 1)
    (z : ν → R) (hz : ∀ v, z v ^ ℓ = 1) (p : ν → Fin W → R)
    (J : ν → Finset (Fin W)) (hsize : ∀ v, (J v).card ≤ s)
    (hsupp : ∀ v i, i ∉ J v → p v i = z v) :
    ∃ T : ν → ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)),
      ∀ (v : ν) (x : Fin W → R) (i : Fin W),
        let H := repairCheck ρ s
        let t := T v (H *ᵥ (p v * x), H *ᵥ x)
        let Z := Hᵀ *ᵥ t.1
        let FZ := Hᵀ *ᵥ t.2
        (p v i - u * (p v i ^ (ℓ + 1) - p v i)) * x i - p v i * Z i + FZ i = z v * x i := by
  classical
  let equiv (v : ν) := (J v).equivFin.symm
  let e (v : ν) : Fin (J v).card ↪ Fin W :=
    (equiv v).toEmbedding.trans (Function.Embedding.subtype _)
  choose L hL using fun v => repairCheck_leftInverse ρ hρ (hsize v) (e v)
  have hbad (v : ν) (i : Fin W) (hi : i ∉ Set.range (e v)) : p v i = z v := by
    apply hsupp v i
    intro himem
    exact hi ⟨(equiv v).symm ⟨i, himem⟩, congrArg Subtype.val ((equiv v).apply_symm_apply _)⟩
  choose T hT using fun v => exists_hermiteRepairTable hu (hz v) (p v)
    (repairCheck ρ s) (e v) (L v) (hL v) (hbad v)
  exact ⟨T, hT⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRepairProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def repairMixRows {m n : ℕ} (H : Matrix (Fin m) (Fin n) R) (x : Fin n → V) (i : Fin m) : V :=
  ∑ j, H i j • x j

/-- One table on two blocks of `s` rows. Each block has one forward and
one inverse conversion per row. -/
noncomputable def ordinaryRepairTable {s : ℕ} (S : V ≃ₗ[R] (ν → R))
    (T : ν → ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)))
    (v₁ v₂ : Fin s → V) : (Fin s → V) × (Fin s → V) :=
  let outputs := fun ω => T ω (fun i => S (v₁ i) ω, fun i => S (v₂ i) ω)
  (fun i => S.symm (fun ω => (outputs ω).1 i), fun i => S.symm (fun ω => (outputs ω).2 i))

/-- The instruction sequence uses one predictor application for `px`,
`ℓ` additional iterations on `px`, and one application to the correction. -/
noncomputable def hermiteRepairProgram {W s : ℕ} (ℓ : ℕ) (u : R) (P : (Fin W → V) → (Fin W → V))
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Width of the spectral-repair window

For at least two digits the base-two logarithm and both integer roundings
are absorbed into an explicit constant in the square-root width bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The manuscript's rounded radius is at most
`4 (ℓ − 1) √(m log(2m))` for every radix and tuple length at least two. -/
theorem repairWindowRadius_le_sqrt_mul_log {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    (repairWindowRadius ℓ m : ℝ) ≤
      (4 * ((ℓ : ℝ) - 1)) * Real.sqrt ((m : ℝ) * Real.log (2 * (m : ℝ))) := by
  let L := Real.log (2 * (m : ℝ))
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  have hL : 1 / 2 ≤ L :=
    hlog₂.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogb : 0 ≤ L / Real.log 2 := by
    exact div_nonneg (by linarith) (by linarith)
  have hr : (repairWindowR m : ℝ) ≤ 4 * L := by
    have hceil := Nat.ceil_lt_add_one hlogb
    have he : repairWindowR m = ⌈L / Real.log 2⌉₊ := by
      rw [repairWindowR, ← Real.natCeil_logb_natCast]
      simp [Real.logb, L]
    rw [he]
    have hd : L / Real.log 2 ≤ 2 * L := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
      nlinarith [mul_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ Real.log 2 - 1/2)]
    linarith
  have h₁ : 1 ≤ (m : ℝ) * L := by
    nlinarith [(mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 2) (by linarith : 0 ≤ L))]
  have hroot : 1 ≤ Real.sqrt ((m : ℝ) * L) := by
    simpa using Real.sqrt_le_sqrt h₁
  have hs : Real.sqrt (2 * (m : ℝ) * repairWindowR m) ≤ 3 * Real.sqrt ((m : ℝ) * L) := by
    calc
      _ ≤ Real.sqrt (9 * ((m : ℝ) * L)) := Real.sqrt_le_sqrt (by
        nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (m : ℝ) * repairWindowR m))
  rw [repairWindowRadius, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  change ((ℓ : ℝ) - 1) * _ ≤ (4 * ((ℓ : ℝ) - 1)) * Real.sqrt ((m : ℝ) * L)
  calc
    _ ≤ ((ℓ : ℝ) - 1) * (4 * Real.sqrt ((m : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast (by omega : 0 ≤ (ℓ : ℤ) - 1))
    _ = _ := by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeWindowRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def countRepairChecks (ℓ m B : ℕ) : ℕ := (ℓ ^ m * B) / (2 * m ^ 3)

end Ring

variable {K V ν : Type*} [Field K] [AddCommGroup V] [Module K V] {ζ : K}

omit [NeZero ℓ] in
/-- The integer interpolation window has the claimed square-root degree bound. -/
theorem repairWindowDegree_le_sqrt_mul_log (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    (repairWindowDegree ℓ m : ℝ) ≤
      8 * ((ℓ : ℝ) - 1) * Real.sqrt ((m : ℝ) * Real.log (2 * m)) + 1 := by
  have h : (repairWindowDegree ℓ m : ℝ) ≤ 2 * (repairWindowRadius ℓ m : ℝ) + 1 := by
    exact_mod_cast repairWindowDegree_le ℓ m
  linarith only [h, repairWindowRadius_le_sqrt_mul_log hℓ hm]

/-- The source chooses the least power of the radix at least `max 2 D`. -/
noncomputable def countPencilOrder (ℓ m : ℕ) : ℕ :=
  ℓ ^ Nat.clog ℓ (max 2 (repairWindowDegree ℓ m))

omit [NeZero ℓ] in
theorem countPencilOrder_bounds (hℓ : 2 ≤ ℓ) (m : ℕ) :
    max 2 (repairWindowDegree ℓ m) ≤ countPencilOrder ℓ m ∧
      countPencilOrder ℓ m < ℓ * max 2 (repairWindowDegree ℓ m) := by
  let M := max 2 (repairWindowDegree ℓ m)
  have hM : 1 < M := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left ..)
  have ht := Nat.clog_pos hℓ hM
  refine ⟨Nat.le_pow_clog hℓ _, ?_⟩
  change ℓ ^ Nat.clog ℓ M < ℓ * M
  rw [← Nat.succ_pred_eq_of_pos ht, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self hℓ hM) (by omega)

omit [NeZero ℓ] in
/-- Explicit stage budget for the `ℓ+2` predictor applications in a repaired batch. -/
theorem countRepair_stages_le (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    ((ℓ : ℝ) + 2) * countPencilOrder ℓ m ≤ ((ℓ : ℝ) + 2) * ℓ *
      (8 * ((ℓ : ℝ) - 1) * Real.sqrt ((m : ℝ) * Real.log (2 * m)) + 2) := by
  have h : (countPencilOrder ℓ m : ℝ) ≤ (ℓ : ℝ) * max 2 (repairWindowDegree ℓ m : ℝ) := by
    exact_mod_cast (countPencilOrder_bounds hℓ m).2.le
  have hd := repairWindowDegree_le_sqrt_mul_log hℓ hm
  have hnonneg : 0 ≤ 8 * ((ℓ : ℝ) - 1) *
      Real.sqrt ((m : ℝ) * Real.log (2 * m)) :=
    mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ (ℓ : ℤ) - 1)))
      (Real.sqrt_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Nat.cast_nonneg ℓ))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeFixedWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def primeClockDigits (ℓ m b : ℕ) : ℕ := (b + 1) ^ (m * ℓ)

/-- Number of independent predictor rows in a single label. -/
noncomputable def primePredictorRows (ℓ m b : ℕ) : ℕ := ℓ ^ m * b ^ primeClockDigits ℓ m b

noncomputable def boxExponent {σ : Type*} [Fintype σ] (b : ℕ) :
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCyclotomicRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointBridgeCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates for the monomial map between the two rectangle endpoints

The change from label-adapted charts to the common paired charts is block
triangular. Its diagonal blocks act invertibly on the summation subspace and
on its quotient. Pulling frequencies back by the dual of the first block
gives the two frequency coordinates needed by the endpoint bridge.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K]

theorem exists_endpoint_chart_blocks {H S P : Type*}
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S] [AddCommGroup P] [Module K P]
    (u : (H × S) ≃ₗ[K] H × P) (hu : ∀ x, (u x).2 = 0 ↔ x.2 = 0) :
    ∃ (a : H ≃ₗ[K] H) (c : S ≃ₗ[K] P),
      (∀ h, u (h, 0) = (a h, 0)) ∧ (∀ s, (u (0, s)).2 = c s) := by
  let f := LinearMap.fst K H P ∘ₗ u.toLinearMap ∘ₗ LinearMap.inl K H S
  let g := LinearMap.snd K H P ∘ₗ u.toLinearMap ∘ₗ LinearMap.inr K H S
  have hfirst (h : H) : u (h, 0) = (f h, 0) :=
    Prod.ext rfl ((hu (h,0)).2 rfl)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have h : u (x,0) = u (y,0) := by rw [hfirst, hfirst, he]
      exact congrArg Prod.fst (u.injective h)
    · intro h
      obtain ⟨⟨z,s⟩,hpre⟩ := u.surjective (h,0)
      have : s = 0 := (hu (z,s)).1 (by rw [hpre])
      subst s
      exact ⟨z, congrArg Prod.fst hpre⟩
  have hg : Function.Bijective g := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro s hs
      exact (hu (0,s)).1 hs
    · intro p
      obtain ⟨⟨h,s⟩,hpre⟩ := u.surjective (0,p)
      refine ⟨s, ?_⟩
      change (u (0,s)).2 = p
      have he : u (h,0) + u (0,s) = (0,p) := by simpa [← map_add] using hpre
      simpa [hfirst] using congrArg Prod.snd he
  exact ⟨LinearEquiv.ofBijective f hf, LinearEquiv.ofBijective g hg, hfirst, fun _ => rfl⟩

theorem exists_endpoint_dot_pullback {I : Type*} [Fintype I] [DecidableEq I]
    (a : (I → K) ≃ₗ[K] (I → K)) :
    ∃ a' : (I → K) ≃ₗ[K] (I → K), ∀ f x, a' f ⬝ᵥ x = f ⬝ᵥ a x := by
  let d := dotProductEquiv K I
  refine ⟨(d.trans a.dualMap).trans d.symm, fun f x => ?_⟩
  change d (d.symm (a.dualMap (d f))) x = _
  rw [d.apply_symm_apply]
  rfl

/-- In label charts aligned with a common subspace and its annihilator, the
pairing splits into two partial Fourier dot products and a residual pairing
depending only on the two chosen representatives. The label summation bases
on the two sides may be chosen independently. -/
theorem exists_endpointBridgeCoordinates {I J E S T : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module K E] [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
    (B : LinearMap.BilinForm K E)
    (e e' : E ≃ₗ[K] (I → K) × (J → K))
    (A : E ≃ₗ[K] (I → K) × S) (Z : E ≃ₗ[K] (J → K) × T)
    (ha : ∀ x, (A x).2 = 0 ↔ (e x).2 = 0)
    (hz : ∀ y, (Z y).2 = 0 ↔ (e' y).1 = 0)
    (hb : ∀ x y, B x y = (e x).1 ⬝ᵥ (e' y).1 + (e x).2 ⬝ᵥ (e' y).2) :
    ∃ (bS : S ≃ₗ[K] (J → K)) (bT : T ≃ₗ[K] (I → K)), ∀ h s p t,
      B (A.symm (h,s)) (Z.symm (p,t)) = h ⬝ᵥ bT t + bS s ⬝ᵥ p +
        B (A.symm (0,s)) (Z.symm (0,t)) := by
  classical
  let u := A.symm.trans e
  let v := (Z.symm.trans e').trans (LinearEquiv.prodComm K _ _)
  have hu (x) : (u x).2 = 0 ↔ x.2 = 0 := by simpa [u] using (ha (A.symm x)).symm
  have hv (y) : (v y).2 = 0 ↔ y.2 = 0 := by simpa [v] using (hz (Z.symm y)).symm
  obtain ⟨a,c,ha₀,hc⟩ := exists_endpoint_chart_blocks u hu
  obtain ⟨z,d,hz₀,hd⟩ := exists_endpoint_chart_blocks v hv
  obtain ⟨a',ha'⟩ := exists_endpoint_dot_pullback a
  obtain ⟨z',hz'⟩ := exists_endpoint_dot_pullback z
  refine ⟨c.trans z', d.trans a', fun h s p t => ?_⟩
  have hA (h) : e (A.symm (h,0)) = (a h, 0) := ha₀ h
  have hZ (p) : e' (Z.symm (p,0)) = (0, z p) := by
    exact Prod.ext (congrArg Prod.snd (hz₀ p)) (congrArg Prod.fst (hz₀ p))
  calc
    _ = B (A.symm (h,0)) (Z.symm (p,0)) + B (A.symm (h,0)) (Z.symm (0,t)) +
        B (A.symm (0,s)) (Z.symm (p,0)) + B (A.symm (0,s)) (Z.symm (0,t)) := by
          have hhs : (h,s) = (h,0) + (0,s) := by simp
          have hpt : (p,t) = (p,0) + (0,t) := by simp
          rw [hhs, hpt, map_add, map_add, map_add, LinearMap.add_apply]
          simp only [map_add, add_assoc]
    _ = _ := by
      rw [hb (A.symm (h,0)) (Z.symm (p,0)), hb (A.symm (h,0)) (Z.symm (0,t)),
        hb (A.symm (0,s)) (Z.symm (p,0)), hA, hZ]
      have hs : (e (A.symm (0,s))).2 = c s := hc s
      have ht : (e' (Z.symm (0,t))).1 = d t := hd t
      simp only [zero_dotProduct, dotProduct_zero, zero_add, add_zero, LinearEquiv.trans_apply,
        hs, ht, hz']
      rw [dotProduct_comm h, ha', dotProduct_comm (d t)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointDual
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paired coordinates adapted to a subspace

Split the primal space along a complement to the chosen subspace. In the dual
coordinates the annihilator is the second coordinate block, and the perfect
pairing becomes the sum of the two coordinate dot products.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module

/-- Coordinate charts for both endpoints of a nondegenerate symmetric pairing. -/
theorem exists_primeEndpointDualCharts {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (B : LinearMap.BilinForm K E)
    (hB : B.Nondegenerate) (hSym : B.IsSymm) (H : Submodule K E) :
    ∃ (c : ℕ) (e e' : E ≃ₗ[K] (Fin (finrank K H) → K) × (Fin c → K)),
      finrank K H + c = finrank K E ∧
      (∀ x, x ∈ H ↔ (e x).2 = 0) ∧
      (∀ s, (∀ x ∈ H, B x s = 0) ↔ (e' s).1 = 0) ∧
      ∀ x s, B x s = (∑ i, (e x).1 i * (e' s).1 i) +
        ∑ j, (e x).2 j * (e' s).2 j := by
  classical
  obtain ⟨C, hc⟩ := H.exists_isCompl
  let v := H.prodEquivOfIsCompl C hc
  let bH := Module.finBasis K H
  let bC := Module.finBasis K C
  let b := (bH.prod bC).map v
  let e := v.symm.trans (bH.equivFun.prodCongr bC.equivFun)
  let e' := ((B.toDual hB).trans b.dualBasis.equivFun).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K)
  have hm (x : E) : x ∈ H ↔ (e x).2 = 0 := by
    change x ∈ H ↔ bC.equivFun (v.symm x).2 = 0
    rw [map_eq_zero_iff _ bC.equivFun.injective]
    exact (H.prodEquivOfIsCompl_symm_apply_snd_eq_zero C hc).symm
  have hp (x s : E) : B x s = (∑ i, (e x).1 i * (e' s).1 i) +
      ∑ j, (e x).2 j * (e' s).2 j := by
    have hv := congrArg (B s) (b.sum_repr x)
    rw [map_sum, Fintype.sum_sum_type] at hv
    simp only [map_smul, smul_eq_mul] at hv
    rw [hSym.eq]
    convert hv.symm using 1
    all_goals try with_reducible_and_instances rfl
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · change b.repr x (Sum.inl i) * b.dualBasis.equivFun (B.toDual hB s) (Sum.inl i) = _
      rw [b.dualBasis_equivFun]
      rfl
    · change b.repr x (Sum.inr i) * b.dualBasis.equivFun (B.toDual hB s) (Sum.inr i) = _
      rw [b.dualBasis_equivFun]
      rfl
  refine ⟨finrank K C, e, e', Submodule.finrank_add_eq_of_isCompl hc, hm, ?_, hp⟩
  intro s
  constructor
  · intro hs
    funext i
    let x := e.symm (Pi.single i 1, 0)
    have hx : e x = (Pi.single i 1, 0) := e.apply_symm_apply _
    have h := hs x ((hm x).mpr (by rw [hx]))
    rw [hp, hx] at h
    simpa [Pi.single_apply, ite_mul] using h
  · intro hs x hx
    rw [hp, hs, (hm x).mp hx]
    simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointSplit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def endpointPartial (F : Matrix H H K) (S : Type*) : Matrix (H × S) (H × S) K :=
  fun o i => if i.2 = o.2 then F o.1 i.1 else 0

/-- Index change between the transformed source and the transposed destination.
The common spectator is preserved and the two frequency coordinates exchange roles. -/
noncomputable def endpointBridgeEquiv (s : S ≃ P × U) (t : T ≃ H × U) : P × T ≃ H × S where
  toFun o := ((t o.2).1, s.symm (o.1, (t o.2).2))
  invFun i := ((s i.2).1, t.symm (i.1, (s i.2).2))
  left_inv o := by simp
  right_inv i := by simp

/-- Middle map between the endpoints. Its diagonal includes normalization,
representative changes and the phases of the distinguished digits. -/
noncomputable def endpointBridge (s : S ≃ P × U) (t : T ≃ H × U) (w : P × T → K) :
    Matrix (P × T) (H × S) K :=
  fun o i => if endpointBridgeEquiv s t o = i then w o else 0

/-- The transfer of the two partial transforms and the bridge between them.
The middle map may depend on the query, whereas neither partial transform does. -/
theorem endpointPartial_bridge_partial_apply [Fintype H] [Fintype P] [Fintype S] [Fintype T]
    (F : Matrix H H K) (G : Matrix P P K) (s : S ≃ P × U) (t : T ≃ H × U) (w : P × T → K)
    (o : P × T) (i : H × S) :
    (endpointPartial G T * (endpointBridge s t w * endpointPartial F S)) o i =
      if (s i.2).2 = (t o.2).2 then
        G o.1 (s i.2).1 * (w ((s i.2).1, o.2) * F (t o.2).1 i.1) else 0 := by
  classical
  have inner (v : P × T) :
      (endpointBridge s t w * endpointPartial F S) v i =
        w v * endpointPartial F S (endpointBridgeEquiv s t v) i := by
    simp [Matrix.mul_apply, endpointBridge, ite_mul]
  rw [Matrix.mul_apply]
  simp only [inner, Fintype.sum_prod_type, endpointPartial, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  have he (p : P) :
      i.2 = s.symm (p, (t o.2).2) ↔ (s i.2).1 = p ∧ (s i.2).2 = (t o.2).2 := by
    rw [s.eq_symm_apply, Prod.ext_iff]
  simp only [endpointBridgeEquiv, Equiv.coe_fn_mk, he, mul_ite, mul_zero]
  by_cases h : (s i.2).2 = (t o.2).2 <;> simp [h]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointFactor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def endpointSelfPair (B : LinearMap.BilinForm (ZMod ℓ) V) (x : (C → V) × (C → V)) : ZMod ℓ :=
  ∑ c, B (x.1 c) (x.2 c)

/-- The two cross terms of the ordinary quadratic kernel. -/
noncomputable def endpointCrossPair (B : LinearMap.BilinForm (ZMod ℓ) V) (x z : (C → V) × (C → V)) : ZMod ℓ :=
  ∑ c, (B (x.1 c) (z.2 c) + B (z.1 c) (x.2 c))

theorem endpointPair_quadratic (B : LinearMap.BilinForm (ZMod ℓ) V)
    (x z : (C → V) × (C → V)) :
    (∑ c, B (x.1 c - z.1 c) (z.2 c - x.2 c)) =
      endpointCrossPair B x z - endpointSelfPair B x - endpointSelfPair B z := by
  unfold endpointSelfPair endpointCrossPair
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [map_sub, LinearMap.sub_apply]
  ring

variable {K H P S T U : Type*} [CommRing K] [NeZero ℓ] [Invertible (ℓ : K)]
variable [Fintype H] [Fintype P] [Fintype S] [Fintype T]
variable {ζ : K}

theorem endpoint_weighted_chain {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (A : Matrix O O K) (M : Matrix O I K) (E : Matrix I I K) (u : I → K) (v : O → K)
    (o : O) (i : I) :
    ((Matrix.diagonal v * A) * (M * (E * Matrix.diagonal u))) o i =
      v o * ((A * (M * E)) o i * u i) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M E, ← Matrix.mul_assoc A (M * E),
    Matrix.diagonal_mul, Matrix.mul_diagonal]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointLabel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def endpointDistinguishedSelection (j : J) :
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

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Endpoint factorization in the original work-row coordinates

The source and destination charts are chosen independently. Conjugating
each endpoint by its own chart keeps it independent of the opposite label.
Only the middle map involves both changes of coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K] {I O X : Type} [Fintype I] [Fintype O] [Fintype X]
variable {M : Matrix X X K} {source : Matrix I I K} {dest : Matrix O O K} {mid : Matrix O I K}

/-- Transport a three-factor endpoint identity to the original index type. -/
theorem endpointFactor_reindex (x : I ≃ X) (z : O ≃ X)
    (h : M.submatrix z x = dest * (mid * source)) :
    M = Matrix.reindex z z dest * Matrix.reindex z x mid * Matrix.reindex x x source := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← h]
  ext o i
  simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleCharged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable abbrev ChargedSupport (L j : ℕ) := ↥((Finset.univ : Finset (Fin L)).powersetCard j)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleCounts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem card_chargedSupports_le (L t : ℕ) :
    Fintype.card ((j : Fin (t+1)) × ChargedSupport L j.val) ≤ 2 ^ L := by
  let f : ((j : Fin (t+1)) × ChargedSupport L j.val) → Finset (Fin L) := fun R => R.2.val
  have hf : Function.Injective f := by
    rintro ⟨j,S⟩ ⟨k,T⟩ he
    change S.val = T.val at he
    have hj : S.val.card = j.val := (Finset.mem_powersetCard.mp S.property).2
    have hk : T.val.card = k.val := (Finset.mem_powersetCard.mp T.property).2
    have hjk : j = k := Fin.ext (hj.symm.trans ((congrArg Finset.card he).trans hk))
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext he)
  simpa using Fintype.card_le_of_injective f hf

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def endpointAxisEquiv : H ≃ₗ[K] A where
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

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleCrossCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def AuxiliarySlice.finChart {H : Submodule K E} (X : AuxiliarySlice e H) :
    E ≃ₗ[K] (Fin (finrank K H) → K) × (K × X.C) :=
  X.chart.symm.trans ((finBasis K H).equivFun.prodCongr (LinearEquiv.refl K _))

theorem AuxiliarySlice.finChart_residual_zero {H : Submodule K E} (X : AuxiliarySlice e H) (x : E) :
    (X.finChart x).2 = 0 ↔ x ∈ H := by
  change (X.chart.symm x).2 = 0 ↔ x ∈ H
  constructor
  · intro hz
    have hh : X.chart ((X.chart.symm x).1,0) = x := by
      rw [← hz]; exact X.chart.apply_symm_apply x
    rw [← hh, X.chart_zero]
    exact Subtype.coe_prop _
  · intro hx
    have he := X.chart_zero (⟨x,hx⟩ : H)
    exact congrArg Prod.snd (X.chart.symm_apply_eq.mpr he.symm)

theorem AuxiliarySlice.finChart_symm_basis {H : Submodule K E} (X : AuxiliarySlice e H)
    (h : H) (s : K × X.C) :
    X.finChart.symm ((finBasis K H).equivFun h,s) = X.chart (h,s) := by
  simp [AuxiliarySlice.finChart]

/-- Exact cross decomposition for arbitrary local slices, including a
degenerate target span. Both frequency permutations are linear. -/
theorem exists_endpointSliceCrossCoordinates (B : LinearMap.BilinForm K E)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (H : Submodule K E)
    (X : AuxiliarySlice e H) (Z : AuxiliarySlice e' (H.orthogonalBilin B)) :
    ∃ (bS : (K × X.C) ≃ₗ[K] (Fin (finrank K (H.orthogonalBilin B)) → K))
      (bT : (K × Z.C) ≃ₗ[K] (Fin (finrank K H) → K)), ∀ h s p t,
      B (X.chart (h,s)) (Z.chart (p,t)) =
        (finBasis K H).equivFun h ⬝ᵥ bT t + bS s ⬝ᵥ (finBasis K (H.orthogonalBilin B)).equivFun p +
          B (X.chart (0,s)) (Z.chart (0,t)) := by
  obtain ⟨c,u,v,_,hu,hv,hpair⟩ := exists_primeEndpointDualCharts B hB hs H
  have hcv (y : E) : y ∈ H.orthogonalBilin B ↔
      ((v.trans (LinearEquiv.prodComm K _ _)) y).2 = 0 := hv y
  have hc : finrank K (H.orthogonalBilin B) = c := by
    simpa using (endpointAxisEquiv _ (H.orthogonalBilin B) hcv).finrank_eq
  subst c
  obtain ⟨bS,bT,hcross⟩ := exists_endpointBridgeCoordinates B u v X.finChart Z.finChart
    (fun x => (X.finChart_residual_zero x).trans (hu x))
    (fun x => (Z.finChart_residual_zero x).trans (hv x)) hpair
  refine ⟨bS,bT,fun h s p t => ?_⟩
  have eq := hcross ((finBasis K H).equivFun h) s ((finBasis K (H.orthogonalBilin B)).equivFun p) t
  have hx := X.finChart_symm_basis 0 s
  have hz := Z.finChart_symm_basis 0 t
  simp only [map_zero] at hx hz
  simpa only [AuxiliarySlice.finChart_symm_basis, hx, hz] using eq

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRoutingPolynomial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleWeights
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- The total contribution from weighted common restrictions at Hamming distance `k`. -/
noncomputable def chargedDistanceWeight {K : Type*} [Semiring K] {t : ℕ}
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

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeStrictSaving
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem exists_bit_width (L : ℕ) (M : ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ M ≤ (2 : ℝ)^b ∧ (1 + b)^L ≤ 2^b := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, hb, hM, hL⟩ := ((eventually_ge_atTop 1).and
    ((hpow.eventually_ge_atTop M).and (hlim.eventually_lt_const
      (by positivity : (0 : ℝ) < 1 / 2^L)))).exists
  refine ⟨b, hb, hM, ?_⟩
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hl' : (b : ℝ)^L * 2^L < 2^b := by
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).mp hL |>.trans_eq (one_mul _)
  have ht : (1+(b:ℝ))^L ≤ (2:ℝ)^b := calc
    (1+(b:ℝ))^L ≤ (b * 2 : ℝ)^L := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow]; exact hl'.le
  exact_mod_cast ht

theorem cost_exponents {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ L v : ℕ, ℓ ≤ L ∧ L - L / ℓ = 2*v ∧
      ((v + 3*(ℓ-1) + 14 : ℕ) : ℝ) < ((2*v : ℕ) : ℝ) * θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((3*(ℓ-1) + 14 : ℕ) : ℝ) / (2*θ - 1))
  have hpos : 0 < 2*θ - 1 := by linarith
  have hh := (div_lt_iff₀ hpos).mp hn
  have hn' : 0 < n := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hh
    linarith [Nat.cast_nonneg (α := ℝ) (ℓ-1)]
  let v := (ℓ-1)*n
  have hv : n ≤ v := Nat.le_mul_of_pos_left _ (by omega)
  have hreal : (n : ℝ) ≤ v := by exact_mod_cast hv
  refine ⟨(2*n)*ℓ, v, Nat.le_mul_of_pos_left _ (by positivity), ?_, ?_⟩
  · rw [Nat.mul_div_cancel _ (by omega : 0 < ℓ)]
    have he : ℓ = (ℓ-1)+1 := by omega
    conv_lhs => lhs; rhs; rw [he]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    dsimp [v]
    ac_rfl
  · push_cast at hh ⊢
    nlinarith only [hh, mul_le_mul_of_nonneg_right hreal hpos.le]

theorem stage_bound {ℓ m q v : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hq : 10 ≤ q) (hℓq : ℓ+2 ≤ q) (hvq : 2*v+2 ≤ q)
    (hmq : m = ℓ*q^(2*v)+1) :
    ((ℓ : ℝ)+2) * countPencilOrder ℓ m ≤ (q : ℝ)^(v+7) := by
  let Q : ℝ := q
  have hQ : 10 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hℓQ : (ℓ : ℝ) + 2 ≤ Q := by dsimp [Q]; exact_mod_cast hℓq
  have hQpow : 1 ≤ Q^(2*v) := one_le_pow₀ hQ₁
  have hmeq : (m : ℝ) = ℓ * Q^(2*v) + 1 := by dsimp [Q]; exact_mod_cast hmq
  have hml : (m : ℝ) ≤ Q^(2*v+1) := by
    rw [pow_succ, hmeq]
    nlinarith only [mul_le_mul_of_nonneg_right hℓQ (zero_le_one.trans hQpow), hQpow]
  have hlog : Real.log (2*(m:ℝ)) ≤ Q^2 := calc
    _ ≤ Real.log (Q^(2*v+2)) := by
      apply Real.log_le_log (by positivity)
      rw [show 2*v+2 = (2*v+1)+1 by omega, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hml (by norm_num : (0:ℝ) ≤ 2),
        mul_le_mul_of_nonneg_left (show 2 ≤ Q by linarith) (pow_nonneg hQ₀.le (2*v+1))]
    _ = ((2*v+2 : ℕ) : ℝ) * Real.log Q := Real.log_pow Q _
    _ ≤ Q * Q := by
      apply mul_le_mul (by dsimp [Q]; exact_mod_cast hvq) (Real.log_le_self hQ₀.le)
        (Real.log_nonneg hQ₁) hQ₀.le
    _ = _ := (sq Q).symm
  have hs : Real.sqrt ((m : ℝ) * Real.log (2*m)) ≤ Q^(v+2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ Q^(2*v+1) * Q^2 := mul_le_mul_of_nonneg_right hml
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*m))) |>.trans
          (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = Q^(2*v+3) := (pow_add ..).symm
      _ ≤ Q^((v+2)*2) := pow_le_pow_right₀ hQ₁ (by omega)
      _ = _ := pow_mul ..
  have hstage := countRepair_stages_le hℓ hm
  have hpart : 8*((ℓ:ℝ)-1)*Real.sqrt ((m:ℝ)*Real.log (2*m)) + 2 ≤ Q^3 * Q^(v+2) := by
    have h8 : 8*((ℓ:ℝ)-1) ≤ Q*Q := by nlinarith [sq_nonneg (Q-8)]
    have hmain := mul_le_mul h8 hs (Real.sqrt_nonneg _) (mul_self_nonneg Q)
    have hh := one_le_pow₀ hQ₁ (n := v+2)
    have hgap : 2 ≤ Q^3-Q*Q := by nlinarith [mul_nonneg (sq_nonneg Q) (show 0 ≤ Q-2 by linarith)]
    nlinarith only [hmain, mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ Q^3-Q*Q), hgap]
  calc
    _ ≤ _ := hstage
    _ ≤ (Q * Q) * (Q^3 * Q^(v+2)) := by
      apply mul_le_mul _ hpart _ (mul_self_nonneg Q)
      · exact mul_le_mul hℓQ (by linarith) (Nat.cast_nonneg _) hQ₀.le
      · have hr : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
        nlinarith [mul_nonneg (show 0 ≤ 8*((ℓ:ℝ)-1) by linarith) (Real.sqrt_nonneg ((m:ℝ)*Real.log (2*m)))]
    _ = Q^(v+7) := by ring

/-- For any constants depending only on the radix and label length, one finite
choice of query count and alphabet gives the strict recursion saving. The same
choice works for every auxiliary dimension within the Gram feature bound. -/
theorem exists_primeKernel_strict_saving {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ℝ}
    (hθ : 1/2 < θ) (C : ℕ → ℝ) :
    ∃ L b m : ℕ, ℓ ≤ L ∧ 1 ≤ b ∧ 2 ≤ m ∧ m ≡ 1 [MOD ℓ] ∧
      ∀ D : ℕ, 1 ≤ D → D ≤ 1 + (1 + L*2^b)^(ℓ-1) →
        let q : ℝ := 2^b
        C L * (((ℓ : ℝ)+2) * countPencilOrder ℓ m * D *
          ((1+(b:ℝ))^L + (m:ℝ)/q^(L-L/ℓ)) + ((m:ℝ)+D)/(m:ℝ)^3) <
          ((2*(m+D-1) : ℕ) : ℝ)^θ := by
  obtain ⟨L, v, hL, hv, hgap⟩ := cost_exponents hℓ hθ
  obtain ⟨b, hb, hbig, hinc⟩ := exists_bit_width L
    (max (C L) ((10 + ℓ + 2 + L + 2*v + 2 : ℕ) : ℝ))
  let q : ℕ := 2^b
  have hqbig : 10 + ℓ + 2 + L + 2*v + 2 ≤ q := by
    have h := (le_max_right _ _).trans hbig
    dsimp [q]
    exact_mod_cast h
  have hq : 10 ≤ q := by omega
  let m := ℓ*q^(2*v)+1
  have hqp : 0 < q^(2*v) := pow_pos (by omega) _
  have hm : 2 ≤ m := by dsimp [m] <;> nlinarith
  refine ⟨L, b, m, hL, hb, hm, ?_, ?_⟩
  · simp [m, Nat.ModEq]
  intro D hD hDrank
  let Q : ℝ := q
  have hQeq : Q = (2:ℝ)^b := by simp [Q,q]
  change C L * (_ + _) < _
  have hQ : 10 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hsmall (i : ℕ) : 1 ≤ Q^i := one_le_pow₀ hQ₁
  have hℓQ : (ℓ:ℝ)+2 ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : ℓ+2 ≤ q)
  have hLQ : (L:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : L ≤ q)
  have hcQ : C L ≤ Q := by rw [hQeq]; exact (le_max_left ..).trans hbig
  have hmeq : (m:ℝ) = ℓ * Q^(2*v) + 1 := by simp [m,Q]
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hstage := stage_bound hℓ hm hq (by omega : ℓ+2 ≤ q) (by omega : 2*v+2 ≤ q) rfl
  have hinc' : (1+(b:ℝ))^L ≤ Q := by dsimp [Q]; exact_mod_cast hinc
  have hcharged : (m:ℝ) / Q^(L-L/ℓ) ≤ Q := by
    rw [hv, div_le_iff₀ (pow_pos hQ₀ _), hmeq]
    nlinarith only [mul_le_mul_of_nonneg_right hℓQ (pow_nonneg hQ₀.le (2*v)), hsmall (2*v)]
  let a := 3*(ℓ-1)
  have haux : (D:ℝ) ≤ Q^(a+1) := by
    have hr : (D:ℝ) ≤ 1+(1 + L*Q)^(ℓ-1) := by dsimp [Q,q]; exact_mod_cast hDrank
    have hpoly : 1+(L:ℝ)*Q ≤ Q^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hLQ hQ₀.le,
        mul_nonneg (show 0 ≤ Q-2 by linarith) (sq_nonneg Q), sq_nonneg (Q-1)]
    have hs := pow_le_pow_left₀ (show 0 ≤ 1+(L:ℝ)*Q by positivity) hpoly (ℓ-1)
    rw [← pow_mul] at hs
    rw [pow_succ]
    nlinarith only [hr, hs, hsmall a, mul_le_mul_of_nonneg_right
      (show 2 ≤ Q by linarith) (pow_nonneg hQ₀.le a)]
  have hhalf : ((ℓ:ℝ)+2) * countPencilOrder ℓ m * D *
      ((1+(b:ℝ))^L + (m:ℝ)/Q^(L-L/ℓ)) ≤ Q^(v+a+10) := calc
    _ ≤ (Q^(v+7) * Q^(a+1)) * Q^2 := by
      apply mul_le_mul _ (by nlinarith [sq_nonneg (Q-1)]) (by positivity) (by positivity)
      exact mul_le_mul hstage haux (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring
  have hrep : ((m:ℝ)+D)/(m:ℝ)^3 ≤ Q^(a+2) := by
    have hmon : (m:ℝ) ≤ (m:ℝ)^3 := by nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (sq_nonneg (m:ℝ))]
    calc
      _ = (m:ℝ)/(m:ℝ)^3 + (D:ℝ)/(m:ℝ)^3 := add_div ..
      _ ≤ 1 + (D:ℝ) := add_le_add ((div_le_one₀ (by positivity)).mpr hmon)
        (div_le_self (by positivity) (by linarith))
      _ ≤ Q^(a+2) := by
        rw [show a+2 = (a+1)+1 by omega, pow_succ]
        nlinarith only [haux, hsmall (a+1), mul_le_mul_of_nonneg_right
          (show 2 ≤ Q by linarith) (pow_nonneg hQ₀.le (a+1))]
  have hupper : C L * (((ℓ:ℝ)+2) * countPencilOrder ℓ m * D *
      ((1+(b:ℝ))^L + (m:ℝ)/Q^(L-L/ℓ)) + ((m:ℝ)+D)/(m:ℝ)^3) ≤
      Q^(v+a+14) := calc
    _ ≤ Q * (Q^(v+a+10) + Q^(v+a+10)) := by
      apply mul_le_mul hcQ _ (by positivity) hQ₀.le
      exact add_le_add hhalf (hrep.trans (pow_le_pow_right₀ hQ₁ (by omega)))
    _ ≤ Q^(v+a+12) := by
      rw [show v+a+12 = (v+a+10)+2 by omega, pow_add Q (v+a+10) 2]
      nlinarith only [mul_le_mul_of_nonneg_right (show 2*Q ≤ Q^2 by nlinarith [sq_nonneg (Q-1)])
        (pow_nonneg hQ₀.le (v+a+10))]
    _ ≤ Q^(v+a+14) := pow_le_pow_right₀ hQ₁ (by omega)
  have harity : Q^(2*v) ≤ ((2*(m+D-1):ℕ):ℝ) := by
    have hbase : q^(2*v) ≤ m := by
      dsimp [m]
      exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)
    dsimp [Q]
    exact_mod_cast (by omega : q^(2*v) ≤ 2*(m+D-1))
  rw [← hQeq]
  apply lt_of_le_of_lt hupper
  calc
    Q^(v+a+14) = Q^((v+a+14:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    _ < Q^(((2*v : ℕ):ℝ)*θ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hgap
    _ = (Q^(2*v))^θ := by rw [Real.rpow_mul hQ₀.le, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) harity (by linarith)

/-- Number of axis calls allocated to a full repair on `R` rows per label.
There are two endpoint incidence lists for the free rectangles, and one
common transform for each charged rectangle and query. -/
noncomputable def primeKernelCallBudget (ℓ L b m D R : ℕ) : ℕ :=
  let q := 2^b
  let N := q^L
  let stages := (ℓ+2) * countPencilOrder ℓ m
  stages * (2*ℓ*D*R) * (2*N*(1+b)^L + m*(2^L*q^(L/ℓ))) +
    4 * (R/(2*m^3)) * (2*(m+D-1)) * N

/-- The predicted call budget divided by the number of independent inputs
falls strictly below the recursion threshold. Expanding every row in a
scalar-extension basis of positive size `H` preserves this ratio. -/
theorem exists_primeKernelCallBudget_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ L b m : ℕ, ℓ ≤ L ∧ 1 ≤ b ∧ 2 ≤ m ∧ m ≡ 1 [MOD ℓ] ∧
      ∀ D : ℕ, 1 ≤ D → D ≤ 1 + (1+L*2^b)^(ℓ-1) →
        ∀ R H : ℕ, 0 < R → 0 < H →
          ((H * primeKernelCallBudget ℓ L b m D R : ℕ) : ℝ) /
            ((H * R * (2^b)^L : ℕ) : ℝ) < ((2*(m+D-1) : ℕ) : ℝ)^θ := by
  let C (L : ℕ) := 8 * (ℓ:ℝ) * (2:ℝ)^L
  obtain ⟨L,b,m,hL,hb,hm,hcong,hcost⟩ := exists_primeKernel_strict_saving hℓ hθ C
  refine ⟨L,b,m,hL,hb,hm,hcong,?_⟩
  intro D hD hDr R H hR hH
  let q : ℝ := 2^b
  let U : ℝ := ((ℓ:ℝ)+2)*countPencilOrder ℓ m*D
  let S : ℝ := (R/(2*m^3) : ℕ)
  let I : ℝ := (1+(b:ℝ))^L
  let X : ℝ := (m:ℝ)/q^(L-L/ℓ)
  have hq : 0 < q := by dsimp [q] <;> positivity
  have hU : 0 ≤ U := by dsimp [U] <;> positivity
  have hI : 0 ≤ I := by dsimp [I] <;> positivity
  have hX : 0 ≤ X := by dsimp [X] <;> positivity
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hℓ' : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hqt : q^(L/ℓ) * q^(L-L/ℓ) = q^L := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self ..)]
  have hXeq : X * q^L = m * q^(L/ℓ) := by
    rw [← hqt]
    dsimp [X]
    field_simp
  have hS : S * (2*m^3) ≤ R := by
    dsimp [S]
    exact_mod_cast Nat.div_mul_le_self R (2*m^3)
  have hA : ((2*(m+D-1) : ℕ):ℝ) ≤ 2*((m:ℝ)+D) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le (m+D) 1)
  have hlb : 1 ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num)
  have hCoef₁ : 4*(ℓ:ℝ) ≤ C L := by dsimp [C]; nlinarith only [hℓ', mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α:=ℝ) ℓ)]
  have hCoef₂ : 2*(ℓ:ℝ)*2^L ≤ C L := by dsimp [C] <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ℓ) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) L)]
  have hCoef₃ : 4 ≤ C L := by linarith
  have hpencil : U * (2*(ℓ:ℝ)) * (2*I + 2^L * X) ≤ C L * (U*(I+X)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hCoef₁ (mul_nonneg hU hI),
      mul_le_mul_of_nonneg_right hCoef₂ (mul_nonneg hU hX)]
  have hconv : 4*S*((2*(m+D-1):ℕ):ℝ)/(R:ℝ) ≤ C L * (((m:ℝ)+D)/m^3) := by
    have hSc : 0 ≤ S := Nat.cast_nonneg _
    calc
      _ ≤ 4*S*(2*((m:ℝ)+D))/(R:ℝ) := by gcongr
      _ ≤ 4 * (((m:ℝ)+D)/m^3) := by
        rw [mul_div_assoc', div_le_div_iff₀ hR' (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hS (show 0 ≤ 4*((m:ℝ)+D) by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoef₃ (by positivity)
  apply lt_of_le_of_lt _ (hcost D hD hDr)
  calc
    _ = U * (2*(ℓ:ℝ)) * (2*I + 2^L*X) + 4*S*((2*(m+D-1):ℕ):ℝ)/R := by
      simp only [primeKernelCallBudget, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      change (H:ℝ) * (((ℓ+2)*countPencilOrder ℓ m) * (2*ℓ*D*R) *
        (2*q^L*I + m*(2^L*q^(L/ℓ))) + 4*S*(2*((m+D-1:ℕ):ℝ))*q^L) /
          (H*R*q^L) = _
      rw [show (m:ℝ)*(2^L*q^(L/ℓ)) = 2^L*(X*q^L) by rw [hXeq]; ring]
      dsimp [U]
      field_simp
    _ ≤ _ := by linarith only [hpencil, hconv]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.MinUncut_Search_RawRationalArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MinUncut.Preprocess
noncomputable abbrev RawRat := ℕ × ℕ × ℕ
namespace RawRat

noncomputable def value (q : RawRat) : ℚ := ((q.1:ℚ)-(q.2.1:ℚ))/((q.2.2:ℚ)+1)
noncomputable def ofNat (n : ℕ) : RawRat := (n,0,0)
noncomputable def add (q r : RawRat) : RawRat :=
  (q.1*(r.2.2+1)+r.1*(q.2.2+1),q.2.1*(r.2.2+1)+r.2.1*(q.2.2+1),
    (q.2.2+1)*(r.2.2+1)-1)
noncomputable def mul (q r : RawRat) : RawRat :=
  (q.1*r.1+q.2.1*r.2.1,q.1*r.2.1+q.2.1*r.1,(q.2.2+1)*(r.2.2+1)-1)
noncomputable def le (q r : RawRat) : Prop :=
  q.1*(r.2.2+1)+r.2.1*(q.2.2+1) ≤ r.1*(q.2.2+1)+q.2.1*(r.2.2+1)
noncomputable instance instDecidableLe (q r : RawRat) : Decidable (le q r) := inferInstanceAs (Decidable (_≤_))

@[simp] lemma value_nat (n : ℕ) : (ofNat n).value=n := by simp [ofNat,value]
lemma product_denominator (a b : ℕ) : (((a+1)*(b+1)-1:ℕ):ℚ)+1=((a:ℚ)+1)*((b:ℚ)+1) := by
  have h : 1≤(a+1)*(b+1) := by nlinarith
  rw [Nat.cast_sub h]
  push_cast
  ring
@[simp] lemma value_add (q r : RawRat) : (add q r).value=q.value+r.value := by
  simp only [add,value,product_denominator]
  push_cast
  have hq : (q.2.2:ℚ)+1≠0 := by positivity
  have hr : (r.2.2:ℚ)+1≠0 := by positivity
  field_simp
  ring
@[simp] lemma value_mul (q r : RawRat) : (mul q r).value=q.value*r.value := by
  simp only [mul,value,product_denominator]
  push_cast
  rw [← mul_div_mul_comm]
  congr 1
  ring

lemma le_iff (q r : RawRat) : le q r ↔ q.value ≤ r.value := by
  unfold le value
  rw [div_le_div_iff₀ (by positivity : (0:ℚ)<q.2.2+1) (by positivity : (0:ℚ) < r.2.2+1)]
  have hc : q.1*(r.2.2+1)+r.2.1*(q.2.2+1) ≤ r.1*(q.2.2+1)+q.2.1*(r.2.2+1) ↔
      (q.1:ℚ)*(r.2.2+1)+(r.2.1:ℚ)*(q.2.2+1)≤(r.1:ℚ)*(q.2.2+1)+(q.2.1:ℚ)*(r.2.2+1) := by
    exact_mod_cast Iff.rfl
  rw [hc]
  constructor <;> intro h <;> nlinarith

end RawRat

namespace RawRat

lemma primrec_add : Primrec₂ add := by
  let p : Primrec (fun q : RawRat × RawRat => q.1.1) := Primrec.fst.comp Primrec.fst
  let n : Primrec (fun q : RawRat × RawRat => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let d : Primrec (fun q : RawRat × RawRat => q.1.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  let p' : Primrec (fun q : RawRat × RawRat => q.2.1) := Primrec.fst.comp Primrec.snd
  let n' : Primrec (fun q : RawRat × RawRat => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let d' : Primrec (fun q : RawRat × RawRat => q.2.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp p d') (Primrec.nat_mul.comp p' d)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp n d') (Primrec.nat_mul.comp n' d)).pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp d d') (Primrec.const 1)))).to₂

lemma primrec_mul : Primrec₂ mul := by
  let p : Primrec (fun q : RawRat × RawRat => q.1.1) := Primrec.fst.comp Primrec.fst
  let n : Primrec (fun q : RawRat × RawRat => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let d : Primrec (fun q : RawRat × RawRat => q.1.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  let p' : Primrec (fun q : RawRat × RawRat => q.2.1) := Primrec.fst.comp Primrec.snd
  let n' : Primrec (fun q : RawRat × RawRat => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let d' : Primrec (fun q : RawRat × RawRat => q.2.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp p p') (Primrec.nat_mul.comp n n')).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp p n') (Primrec.nat_mul.comp n p')).pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp d d') (Primrec.const 1)))).to₂

lemma primrec_le : PrimrecRel le := by

  let p : Primrec (fun q : RawRat × RawRat => q.1.1) := Primrec.fst.comp Primrec.fst
  let n : Primrec (fun q : RawRat × RawRat => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let d : Primrec (fun q : RawRat × RawRat => q.1.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  let p' : Primrec (fun q : RawRat × RawRat => q.2.1) := Primrec.fst.comp Primrec.snd
  let n' : Primrec (fun q : RawRat × RawRat => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let d' : Primrec (fun q : RawRat × RawRat => q.2.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p d') (Primrec.nat_mul.comp n' d))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p' d) (Primrec.nat_mul.comp n d'))

end RawRat
end MinUncut.Preprocess

namespace MinUncut.Preprocess

lemma primrec_gcd : Primrec₂ Nat.gcd := by
  have hd : PrimrecRel (fun a b : ℕ=>a ∣ b) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).of_eq
      (by intro p; exact Nat.dvd_iff_mod_eq_zero.symm)
  have hf : Primrec (fun p : ℕ × ℕ => Nat.findGreatest (fun k=>k∣p.1 ∧ k∣p.2) p.2) :=
    Primrec.nat_findGreatest Primrec.snd
      ((hd.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).and
       (hd.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  apply (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst hf).to₂.of_eq
  intro m n
  by_cases hn : n=0
  · simp [hn]
  · simp only [hn,ite_false, if_false]
    have hgn : m.gcd n≤n := Nat.gcd_le_right m (by omega)
    have hdvd : (Nat.findGreatest (fun k=>k∣m ∧ k∣n) n) ∣ m.gcd n := by
      have hh := Nat.findGreatest_spec (P:=fun k=>k∣m ∧ k∣n) hgn ⟨Nat.gcd_dvd_left m n,Nat.gcd_dvd_right m n⟩
      exact Nat.dvd_gcd hh.1 hh.2
    apply Nat.le_antisymm
    · exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (by omega)) hdvd
    · exact Nat.le_findGreatest hgn ⟨Nat.gcd_dvd_left m n,Nat.gcd_dvd_right m n⟩

open Encodable

end MinUncut.Preprocess

section
attribute [fun_prop] Computable ComputablePred

end

end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedNorm
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- The matrix of the exact pass, acting on the Euclidean array space. -/
noncomputable def matrixIsometry (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I :=
  Unitary.linearIsometryEquiv <|
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) M,
      Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)) (Matrix.mem_unitaryGroup_iff'.2 hM)⟩

@[simp] theorem matrixIsometry_apply (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) (x : I → ℂ) :
    matrixIsometry M hM (toLp 2 x) = toLp 2 (M *ᵥ x) := rfl

@[simp] theorem matrixIsometry_symm_apply (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) (x : I → ℂ) :
    (matrixIsometry M hM).symm (toLp 2 x) = toLp 2 (Mᴴ *ᵥ x) := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) M) (toLp 2 x) = _
  rw [← map_star]
  rfl

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionLayers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rounding across a sequence of unitary transform layers

The local accuracy of a represented layer need only hold inside its working
range. The induction bounds all represented boundary norms and hence licenses
the local estimate for the next invocation. Forward and adjoint transforms use
the same estimate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Value of a stream after a prefix of the exact layers. -/
noncomputable def exactLayerPrefix (U : ℕ → E →ₗᵢ[𝕜] E) (x : E) : ℕ → E
  | 0 => x
  | j + 1 => U j (exactLayerPrefix U x j)

theorem norm_exactLayerPrefix (U : ℕ → E →ₗᵢ[𝕜] E) (x : E) (j : ℕ) :
    ‖exactLayerPrefix U x j‖ = ‖x‖ := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [exactLayerPrefix, LinearIsometry.norm_map] using ih

/-- Error grows by at most one local tolerance per executed layer. The
hypothesis on a rounded step applies only when its input norm is in range. -/
theorem roundedLayerPrefix_bound (U : ℕ → E →ₗᵢ[𝕜] E) (v : ℕ → E) (m : ℕ)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : ‖v 0‖ + m * δ ≤ R)
    (hstep : ∀ j < m, ‖v j‖ ≤ R → ‖v (j + 1) - U j (v j)‖ ≤ δ)
    {j : ℕ} (hj : j ≤ m) :
    ‖v j - exactLayerPrefix U (v 0) j‖ ≤ j * δ ∧ ‖v j‖ ≤ R := by
  induction j with
  | zero =>
    simpa [exactLayerPrefix] using
      (show ‖v 0‖ ≤ R by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hδ])
  | succ j ih =>
    obtain ⟨herr, hin⟩ := ih (by omega)
    have hprev :
        ‖U j (v j) - U j (exactLayerPrefix U (v 0) j)‖ ≤ j * δ := by
      rwa [← map_sub, LinearIsometry.norm_map]
    have hnew : ‖v (j + 1) - exactLayerPrefix U (v 0) (j + 1)‖ ≤ (j + 1 : ℕ) * δ := by
      calc
        _ ≤ ‖v (j + 1) - U j (v j)‖ +
            ‖U j (v j) - U j (exactLayerPrefix U (v 0) j)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ + j * δ := add_le_add (hstep j (by omega) hin) hprev
        _ = ((j + 1 : ℕ) : ℝ) * δ := by push_cast <;> ring
    refine ⟨hnew, ?_⟩
    calc
      ‖v (j + 1)‖ ≤ ‖v (j + 1) - exactLayerPrefix U (v 0) (j + 1)‖ +
          ‖exactLayerPrefix U (v 0) (j + 1)‖ := norm_le_norm_sub_add _ _
      _ ≤ ((j + 1 : ℕ) : ℝ) * δ + ‖v 0‖ := by
        rw [norm_exactLayerPrefix]
        exact add_le_add hnew le_rfl
      _ ≤ R := by
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
        linarith [mul_le_mul_of_nonneg_right hcast hδ]

/-- The manuscript's precision budget for either transform, including every
intermediate layer boundary. The depth hypothesis is a coarse upper bound
for the synchronized schedule. -/
theorem transformLayerPrecision (U : ℕ → E →ₗᵢ[𝕜] E) (v : ℕ → E) {k m : ℕ}
    (hk : 1 ≤ k) (hm : m ≤ 2 ^ (10 * k))
    (hv : ‖v 0‖ ≤ (2 : ℝ) ^ (12 * k))
    (hstep : ∀ j < m, ‖v j‖ ≤ (2 : ℝ) ^ (13 * k) →
      ‖v (j + 1) - U j (v j)‖ ≤ 1 / (2 : ℝ) ^ (50 * k))
    {j : ℕ} (hj : j ≤ m) :
    ‖v j - exactLayerPrefix U (v 0) j‖ ≤ 1 / (2 : ℝ) ^ (40 * k) ∧
      ‖v j‖ ≤ (2 : ℝ) ^ (13 * k) := by
  have htotal : (m : ℝ) * (1 / 2 ^ (50 * k)) ≤ 1 / 2 ^ (40 * k) := by
    have hmc : (m : ℝ) ≤ 2 ^ (10 * k) := by exact_mod_cast hm
    calc
      _ ≤ (2 : ℝ) ^ (10 * k) * (1 / 2 ^ (50 * k)) :=
        mul_le_mul_of_nonneg_right hmc (by positivity)
      _ = 1 / 2 ^ (40 * k) := by
        rw [show 50 * k = 10 * k + 40 * k by omega, pow_add]
        field_simp
  have hone : (1 : ℝ) ≤ 2 ^ (12 * k) := one_le_pow₀ (by norm_num)
  have htwo : (2 : ℝ) ≤ 2 ^ k := by
    simpa using (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hk)
  have hslack : (1 : ℝ) / 2 ^ (40 * k) ≤ 1 := by
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hR : ‖v 0‖ + m * (1 / (2 : ℝ) ^ (50 * k)) ≤ 2 ^ (13 * k) := by
    rw [show 13 * k = 12 * k + k by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (2 : ℝ) ^ (12 * k))]
  obtain ⟨he, hr⟩ := roundedLayerPrefix_bound U v m (by positivity) hR hstep hj
  have hjc : (j : ℝ) ≤ m := by exact_mod_cast hj
  exact ⟨(he.trans (mul_le_mul_of_nonneg_right hjc (by positivity))).trans htotal, hr⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductMatrixLayers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of a fixed-point transform

A factorization lists its leftmost factor first. Matrix-vector execution applies
its factors from right to left. For the adjoint transform the order reverses and
each individual matrix is replaced by its conjugate transpose.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductMatrixLayers

open Matrix WithLp SynchronizedPadding
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable abbrev Square (ι : Type*) := Matrix ι ι ℂ

/-- The instruction at tick `j` of a right-to-left matrix product. -/
noncomputable def atTick (ms : List (Square ι)) (j : ℕ) : Square ι := ms.reverse[j]?.getD 1

noncomputable def UnitaryFactors (ms : List (Square ι)) : Prop := ∀ M ∈ ms, Mᴴ * M = 1

theorem unitary_atTick {ms : List (Square ι)} (h : UnitaryFactors ms) (j : ℕ) :
    (atTick ms j)ᴴ * atTick ms j = 1 := by
  unfold atTick
  cases e : ms.reverse[j]? with
  | none => simp
  | some m =>
    exact h m (List.mem_reverse.mp (List.mem_of_getElem? e))

/-- Execute the exact local isometry of the current factor. -/
noncomputable def ideal (ms : List (Square ι)) (h : UnitaryFactors ms) (j : ℕ) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (matrixIsometry _ (unitary_atTick h j)).toLinearIsometry

end
end ProductMatrixLayers

namespace ProductRecovery

open IntegerMultiplication
noncomputable section
variable {ι : Type} [Fintype ι]

namespace Layers

variable {k : ℕ}
noncomputable abbrev Space (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

end Layers

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem sixty_le_pow {j : ℕ} (hj : 10 ≤ j) : 60 * (j+1) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [Nat.pow_succ]; omega

end SynchronizedBlocks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving a rounded matrix pass between address layouts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open Matrix WithLp SynchronizedPadding ProductMatrixLayers
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {k : ℕ}

variable [DecidableEq α] [DecidableEq β]

theorem unitary_reindex (e : α ≃ β) (M : Square β) (h : Mᴴ * M = 1) :
    (M.submatrix e e)ᴴ * M.submatrix e e = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Fifteen batches of width `b / 8` suffice for every block with eight fibers. -/
theorem batchCapacity {b : ℕ} (hb : 8 ≤ b) : b ≤ 15 * (b / 8) := by omega

/-- Batch containing the indicated physical fiber. -/
noncomputable def batchOf {b : ℕ} (hb : 8 ≤ b) (i : Fin b) : Fin 15 :=
  ⟨i.val / (b / 8), (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (lt_of_lt_of_le i.isLt (batchCapacity hb))⟩

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedComplement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restoring borrowed coordinates of a short Fourier transform

A rectangular isometry embeds the active Fourier fiber into the borrowed coordinate
space. Conjugating an extended phase diagonal by the amplified unitary cancels its
unknown action on the orthogonal complement.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Extend an operator on the embedded fiber by identity on its orthogonal complement. -/
noncomputable def extend (E : Matrix κ ι ℂ) (D : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  1 + E * (D - 1) * Eᴴ

/-- The original coordinates receive precisely the operator supplied on the fiber. -/
theorem extend_on_fiber (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (D : Matrix ι ι ℂ) :
    extend E D * E = E * D := by
  rw [extend, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ Eᴴ E, hE, Matrix.mul_one,
    Matrix.mul_sub, Matrix.mul_one]
  abel

theorem extend_mul (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (D F : Matrix ι ι ℂ) :
    extend E D * extend E F = extend E (D * F) := by
  unfold extend
  simp only [add_mul, mul_add, one_mul, mul_one]
  have hprod : E * (D - 1) * Eᴴ * (E * (F - 1) * Eᴴ) =
      E * ((D - 1) * (F - 1)) * Eᴴ := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E, hE]
  rw [hprod]
  have hsum : (D - 1) + (F - 1) + (D - 1) * (F - 1) = D * F - 1 := by
    noncomm_ring
  rw [← hsum]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- Conjugating an extended diagonal by a unitary uses only its restriction to the fiber. -/
theorem conjugate_extend (E : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) (U D : Matrix ι ι ℂ)
    (hB : Bᴴ * B = 1) (hU : U * Uᴴ = 1) (h : B * E = E * U) :
    Bᴴ * extend E D * B = extend E (Uᴴ * D * U) := by
  have hleft : Bᴴ * E = E * Uᴴ := calc
    Bᴴ * E = Bᴴ * (E * U * Uᴴ) := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = E * Uᴴ := by rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  have hright : Eᴴ * B = U * Eᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      using congrArg Matrix.conjTranspose hleft
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  unfold extend
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hB]
  congr 1
  have hcore : Uᴴ * (D - 1) * U = Uᴴ * D * U - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU']
  rw [← hcore]
  calc
    Bᴴ * (E * (D - 1) * Eᴴ) * B = (Bᴴ * E) * (D - 1) * (Eᴴ * B) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hleft, hright]; simp only [Matrix.mul_assoc]

/-- Three extended phase diagonals and a pair of amplified unitaries implement
the desired transform while restoring every borrowed coordinate. -/
theorem restore_complement (E : Matrix κ ι ℂ) (B : Matrix κ κ ℂ)
    (U D₁ D₂ D₃ : Matrix ι ι ℂ) (hE : Eᴴ * E = 1) (hB : Bᴴ * B = 1)
    (hU : U * Uᴴ = 1) (h : B * E = E * U)
    (hfactor : D₁ * (Uᴴ * D₂ * U) * D₃ = U) :
    extend E D₁ * Bᴴ * extend E D₂ * B * extend E D₃ = extend E U := by
  calc
    _ = extend E D₁ * (Bᴴ * extend E D₂ * B) * extend E D₃ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [conjugate_extend E B U D₂ hB hU h, extend_mul E hE, extend_mul E hE, hfactor]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowedPass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

section Matrix

open Matrix

/-- Coordinate inclusion of the primary cells of a row in its borrowed workspace. -/
noncomputable def rowInclusion (a c : ℕ) : Matrix (Fin a ⊕ Fin c) (Fin a) ℂ := fromRows 1 0

theorem extend_rowInclusion (U : Matrix (Fin a) (Fin a) ℂ) (c : ℕ) :
    ShortFourier.extend (rowInclusion a c) U = fromBlocks U 0 0 1 := by
  rw [ShortFourier.extend, rowInclusion, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_one, conjTranspose_zero, fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
    fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
  rw [← fromBlocks_one (l := Fin a) (m := Fin c), fromBlocks_add]
  simp

end Matrix

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedDilation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Apply a Fourier matrix on the first half and leave the second half untouched. -/
noncomputable def firstHalf (F : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks F 0 0 1

theorem firstHalf_isometry (F : Matrix ι ι ℂ) (h : Fᴴ * F = 1) :
    (firstHalf F)ᴴ * firstHalf F = 1 := by
  simp [firstHalf, fromBlocks_conjTranspose, fromBlocks_multiply, h]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Embed active coordinates on the first tape half with zero borrowed coordinates. -/
noncomputable def firstHalfInclusion (E : Matrix ι κ ℂ) : Matrix (ι ⊕ ι) κ ℂ :=
  fromRows E 0

omit [DecidableEq ι] [Fintype κ] in
theorem firstHalfInclusion_isometry (E : Matrix ι κ ℂ) (hE : Eᴴ * E = 1) :
    (firstHalfInclusion E)ᴴ * firstHalfInclusion E = 1 := by
  simp [firstHalfInclusion, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hE]


omit [Fintype ι] in
theorem extend_adjoint (E : Matrix ι κ ℂ) (D : Matrix κ κ ℂ) :
    (extend E D)ᴴ = extend E Dᴴ := by
  simp only [extend, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
    conjTranspose_sub, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem extend_isometry (E : Matrix ι κ ℂ) (D : Matrix κ κ ℂ) (hE : Eᴴ * E = 1)
    (hD : Dᴴ * D = 1) : (extend E D)ᴴ * extend E D = 1 := by
  rw [extend_adjoint, extend_mul _ hE, hD]
  simp [extend]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPaddedChirp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem window_mod_injective {a r : ℕ} (hr : 2*a-1 ≤ r)
    {x y : ℤ} (hx : x ∈ Ioo (-(a : ℤ)) (a : ℤ)) (hy : y ∈ Ioo (-(a : ℤ)) (a : ℤ))
    (h : x % (r : ℤ) = y % (r : ℤ)) : x = y := by
  rw [mem_Ioo] at hx hy
  have hxy : x ≡ y [ZMOD (r : ℤ)] := h
  rcases lt_trichotomy x y with hlt | he | hgt
  · have := Int.le_of_dvd (by omega : 0 < y - x) hxy.dvd
    omega
  · exact he
  · have := Int.le_of_dvd (by omega : 0 < x - y) hxy.symm.dvd
    omega

theorem val_sub_emod {r : ℕ} (i j : Fin r) :
    ((i - j).val : ℤ) = ((i.val : ℤ) - j.val) % r := by
  have h₁ := i.isLt
  have h₂ := j.isLt
  rw [Fin.intCast_val_sub_eq_sub_add_ite]
  split_ifs with h
  · have := Fin.le_def.mp h
    simp [Int.emod_eq_of_lt (by omega : 0 ≤ (i.val : ℤ) - j.val) (by omega : (i.val : ℤ) - j.val < r)]
  · have hh : i.val < j.val := Fin.lt_def.mp (lt_of_not_ge h)
    have hpos : 0 ≤ (i.val : ℤ) - j.val + r := by omega
    have hlt : (i.val : ℤ) - j.val + r < r := by omega
    rw [← Int.add_emod_right ((i.val : ℤ) - j.val) (r : ℤ), Int.emod_eq_of_lt hpos hlt]

/-- The isometric inclusion of the occupied coordinates into the padded array. -/
noncomputable def firstCoords {a r : ℕ} (har : a ≤ r) : Matrix (Fin r) (Fin a) ℂ :=
  fun i j => if i = j.castLE har then 1 else 0

/-- Zero extension followed by restriction to the first coordinates is the
principal submatrix operation used above. -/
theorem firstCoords_compression {a r : ℕ} (har : a ≤ r) (M : Matrix (Fin r) (Fin r) ℂ) :
    (firstCoords har)ᴴ * M * firstCoords har = M.submatrix (Fin.castLE har) (Fin.castLE har) := by
  ext i j
  classical
  simp [Matrix.mul_apply, firstCoords, Matrix.conjTranspose_apply, mul_ite, ite_mul]

theorem firstCoords_isometry {a r : ℕ} (har : a ≤ r) :
    (firstCoords har)ᴴ * firstCoords har = 1 := by
  have h := firstCoords_compression har 1
  rw [Matrix.mul_one] at h
  rw [h]
  apply Matrix.submatrix_one
  exact fun _ _ e => Fin.ext (congrArg (fun k : Fin r => k.val) e)

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRestoration
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact amplification of a compressed short Fourier transform

The rectangular matrices `X` and `Y` embed the same active input fiber in the
ambient space, before and after the desired unitary, respectively. Reflection
in their images acts by a planar rotation. All the formulas are identities on
the whole fiber, including linear combinations of its coordinate vectors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedRestoration

open Matrix
open scoped Matrix ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Product of the reflection in the first image and the negative reflection
in the second image, in order of matrix action. -/
noncomputable def reflectPair (X Y : Matrix m n ℂ) : Matrix m m ℂ :=
  ((2 : ℝ) • (X * Xᴴ) - 1) * (1 - (2 : ℝ) • (Y * Yᴴ))

/-- The two real amplitudes after an arbitrary number of applications. The
factor `cos φ` avoids a division even in the degenerate angle cases. -/
theorem rotation (X Y : Matrix m n ℂ) (φ : ℝ)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hYX : Yᴴ * X = Real.sin φ • 1) (j : ℕ) :
    Real.cos φ • ((reflectPair X Y)^j * X) =
      Real.cos ((2 * (j : ℝ) + 1) * φ) • X + Real.sin (2 * j * φ) • Y := by
  have hXY : Xᴴ * Y = Real.sin φ • 1 := by
    simpa using congrArg Matrix.conjTranspose hYX
  have hx : reflectPair X Y * X =
      (1 - 4 * (Real.sin φ)^2) • X + (2 * Real.sin φ) • Y := by
    simp only [reflectPair, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, hX, hXY, hYX, Matrix.mul_one]
    module
  have hy : reflectPair X Y * Y = (-2 * Real.sin φ) • X + Y := by
    simp only [reflectPair, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, hY, hXY, Matrix.mul_one]
    module
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_smul, ih, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, hx, hy]
    push_cast
    set θ := 2 * (j : ℝ) * φ
    rw [show (2 * (j : ℝ) + 1) * φ = θ + φ by dsimp [θ]; ring,
      show (2 * ((j : ℝ) + 1) + 1) * φ = θ + φ + (φ + φ) by dsimp [θ]; ring,
      show 2 * ((j : ℝ) + 1) * φ = θ + (φ + φ) by dsimp [θ]; ring]
    simp only [Real.cos_add, Real.sin_add]
    match_scalars
    · linear_combination (3 * Real.sin θ * Real.sin φ - Real.cos θ * Real.cos φ) *
        Real.sin_sq_add_cos_sq φ
    · linear_combination -Real.sin θ * Real.sin_sq_add_cos_sq φ

/-- With the prescribed initial angle, the final reflection lands exactly on
the target embedding. -/
theorem amplify (X Y : Matrix m n ℂ) (j : ℕ)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hYX : Yᴴ * X = Real.sin (Real.pi / (4 * (j : ℝ) + 2)) • 1) :
    (reflectPair X Y)^j * X = Y := by
  set φ := Real.pi / (4 * (j : ℝ) + 2)
  by_cases hj : j = 0
  · subst j
    have hYX' : Yᴴ * X = 1 := by simpa [φ] using hYX
    have hXY : Xᴴ * Y = 1 := by simpa using congrArg Matrix.conjTranspose hYX'
    have hpos : (X - Y)ᴴ * (X - Y) = 0 := by
      simp [Matrix.sub_mul, Matrix.mul_sub, hX, hY, hXY, hYX']
    simpa using sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hpos)
  have hφ : 0 < φ := by dsimp [φ] <;> positivity
  have hlt : φ < Real.pi / 2 := by
    dsimp [φ]
    gcongr
    exact_mod_cast (by omega : 2 < 4 * j + 2)
  have hcos : Real.cos φ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
  have hangle : (2 * (j : ℝ) + 1) * φ = Real.pi / 2 := by
    dsimp [φ]
    field_simp
    ring
  have hsin : Real.sin (2 * j * φ) = Real.cos φ := by
    rw [show 2 * (j : ℝ) * φ = Real.pi / 2 - φ by linarith [hangle], Real.sin_sub]
    simp
  have h := rotation X Y φ hX hY hYX j
  rw [hangle, Real.cos_pi_div_two, zero_smul, zero_add, hsin] at h
  exact (smul_right_injective _ hcos) h


/-- Compression of a unitary by the active coordinates. Applying the two
reflections `j` times recovers the desired unitary exactly on those coordinates.
`E` may be any isometric inclusion of the active block. -/
theorem amplify_compression (E : Matrix m n ℂ) (V : Matrix m m ℂ) (U : Matrix n n ℂ)
    (j : ℕ) (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1)
    (hc : Eᴴ * V * E = Real.sin (Real.pi / (4 * (j : ℝ) + 2)) • U) :
    (((2 : ℝ) • (V * (E * Eᴴ) * Vᴴ) - 1) * (1 - (2 : ℝ) • (E * Eᴴ)))^j *
      V * E = E * U := by
  set φ := Real.pi / (4 * (j : ℝ) + 2)
  have hX : (V * E)ᴴ * (V * E) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV,
      Matrix.one_mul, hE]
  have hY : (E * U)ᴴ * (E * U) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE,
      Matrix.one_mul, hU]
  have hYX : (E * U)ᴴ * (V * E) = Real.sin φ • 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hc,
      Matrix.mul_smul, hU]
  have h := amplify (V * E) (E * U) j hX hY hYX
  have outside : E * U * (E * U)ᴴ = E * Eᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul]
  have inside : V * E * (V * E)ᴴ = V * (E * Eᴴ) * Vᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [reflectPair, outside, inside] at h
  rw [Matrix.mul_assoc _ V E]
  exact h

end SynchronizedRestoration

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRestoreCircuit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem reflection_unitary (X : Matrix m n ℂ) (hX : Xᴴ * X = 1) :
    (2 : ℝ) • (X * Xᴴ) - 1 ∈ Matrix.unitaryGroup m ℂ := by
  set P := X * Xᴴ
  have hP : Pᴴ = P := by simp [P]
  have hP₂ : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc X, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]
  apply Matrix.mem_unitaryGroup_iff'.2
  change (((2 : ℝ) • P - 1)ᴴ) * ((2 : ℝ) • P - 1) = 1
  rw [two_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hP, Matrix.conjTranspose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hP₂]
  abel

/-- Actual product of the reflections in the compressed subspaces followed by the
original unitary. -/
noncomputable def amplifiedCircuit (E : Matrix m n ℂ) (V : Matrix m m ℂ) (j : ℕ) :
    Matrix m m ℂ :=
  (((2 : ℝ) • (V * (E * Eᴴ) * Vᴴ) - 1) * (1 - (2 : ℝ) • (E * Eᴴ))) ^ j * V

/-- Unitarity on the whole space, including the auxiliary coordinates. -/
theorem amplifiedCircuit_unitary (E : Matrix m n ℂ) (V : Matrix m m ℂ) (j : ℕ)
    (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1) :
    amplifiedCircuit E V j ∈ Matrix.unitaryGroup m ℂ := by
  have hv : V ∈ Matrix.unitaryGroup m ℂ := Matrix.mem_unitaryGroup_iff'.2 hV
  have hVE : (V * E)ᴴ * (V * E) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hE]
  have hfirst := reflection_unitary (V * E) hVE
  rw [Matrix.conjTranspose_mul] at hfirst
  have heq : V * E * (Eᴴ * Vᴴ) = V * (E * Eᴴ) * Vᴴ := by simp [Matrix.mul_assoc]
  rw [heq] at hfirst
  have hsecond : 1 - (2 : ℝ) • (E * Eᴴ) ∈ Matrix.unitaryGroup m ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.2
    change (1 - (2 : ℝ) • (E * Eᴴ))ᴴ * (1 - (2 : ℝ) • (E * Eᴴ)) = 1
    rw [← neg_sub ((2 : ℝ) • (E * Eᴴ)) 1, Matrix.conjTranspose_neg, neg_mul_neg]
    exact Matrix.mem_unitaryGroup_iff'.1 (reflection_unitary E hE)
  exact (Matrix.unitaryGroup m ℂ).mul_mem
    ((Matrix.unitaryGroup m ℂ).pow_mem ((Matrix.unitaryGroup m ℂ).mul_mem hfirst hsecond) j) hv

/-- With the calibrated compression and the three phase diagonals factoring the
short transform, the explicit amplified circuit realizes it and restores all
borrowed coordinates. -/
theorem exact_restored_circuit (E : Matrix m n ℂ) (V : Matrix m m ℂ)
    (U D₁ D₂ D₃ : Matrix n n ℂ) (j : ℕ)
    (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    (hc : Eᴴ * V * E = Real.sin (Real.pi / (4 * (j : ℝ) + 2)) • U)
    (hfactor : D₁ * (Uᴴ * D₂ * U) * D₃ = U) :
    extend E D₁ * (amplifiedCircuit E V j)ᴴ * extend E D₂ * amplifiedCircuit E V j *
      extend E D₃ = extend E U := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  apply restore_complement E (amplifiedCircuit E V j) U D₁ D₂ D₃ hE
    (Matrix.mem_unitaryGroup_iff'.1 <| amplifiedCircuit_unitary E V j hE hV) hU'
    (amplify_compression E V U j hE hV hU hU' hc) hfactor

end SynchronizedRestoration

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedShortTransform
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- The active fiber inside the first half of the doubled padded array. -/
noncomputable def activeFiber {a r : ℕ} (har : a ≤ r) := firstHalfInclusion (firstCoords har)

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAuxiliaryLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem activeFiber_entry {a r : ℕ} (har : a ≤ r) (i : Fin r ⊕ Fin r) (j : Fin a) :
    activeFiber har i j = if i = Sum.inl (Fin.castLE har j) then 1 else 0 := by
  cases i <;> simp [activeFiber, firstHalfInclusion, firstCoords]

theorem rowInclusion_entry {a c : ℕ} (i : Fin a ⊕ Fin c) (j : Fin a) :
    rowInclusion a c i j = if i = Sum.inl j then 1 else 0 := by
  cases i <;> simp [rowInclusion, Matrix.one_apply]

theorem extend_submatrix {X Y A : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype A] [DecidableEq A]
    (E : Matrix X A ℂ) (U : Matrix A A ℂ) (f : Y ≃ X) :
    (extend E U).submatrix f f = extend (E.submatrix f id) U := by
  ext i j
  simp only [extend, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq,
    Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Successive transforms of the individual axes of one small block. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset SynchronizedPadding

noncomputable section

variable {m : ℕ} {A : Fin m → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The single nonidentity factor in an axis pass. -/
noncomputable def atAxis (U : ∀ i, Matrix (A i) (A i) ℂ) (j : Fin m) : ∀ i, Matrix (A i) (A i) ℂ :=
  Function.update 1 j (U j)

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadix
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

open IntegerMultiplication
open Matrix

noncomputable section

variable {k : ℕ}

inductive Gate (k : ℕ) where
  | twiddle (i : Fin k)
  | butterfly (i : Fin k)

/-- The word is in matrix-product order. -/
noncomputable def word : List (Fin k) → List (Gate k)
  | [] => []
  | i :: is => word is ++ [.twiddle i, .butterfly i]

end

end ShortFourier.Radix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowedPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def place {a r : ℕ} (har : a ≤ r) (j : Fin a) : Fin r ⊕ Fin r :=
  Sum.inl (j.castLE har)

theorem active_entry {a r : ℕ} (har : a ≤ r) (x : Fin r ⊕ Fin r) (j : Fin a) :
    activeFiber har x j = if x = place har j then 1 else 0 := by
  cases x <;> simp [activeFiber, firstHalfInclusion, fromRows, Sum.elim, firstCoords, place]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPrimitiveHalf
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting aligned pair layers to the first half of a borrowed block

A primitive on the first half preserves its kind. For a pair layer the second
half receives a full set of idle pairs, so it can execute the same unconditional
Walsh rounds on the common address bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix

variable {A I : Type*} [DecidableEq A] [DecidableEq I]

omit [DecidableEq I] in
theorem firstHalf_phase (d : A → ℂ) :
    firstHalf (diagonal d) = diagonal (Sum.elim d fun _ : A => 1) := by
  ext x y
  cases x <;> cases y <;> simp [firstHalf, diagonal_apply, one_apply]

variable [Fintype A]

/-- The first-half embedding preserves matrix products. -/
theorem firstHalf_mul (M N : Matrix A A ℂ) :
    firstHalf (M * N) = firstHalf M * firstHalf N := by
  simp [firstHalf, fromBlocks_multiply]

theorem firstHalf_prod (w : List (Matrix A A ℂ)) :
    (w.map firstHalf).prod = firstHalf w.prod := by
  induction w with
  | nil => simp [firstHalf, fromBlocks_one]
  | cons M w ih => simp [ih, firstHalf_mul]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedStageUnitary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

open Matrix SynchronizedPadding

theorem unitary_submatrix {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix X X ℂ) (h : Mᴴ * M = 1) (e : Y ≃ X) :
    (M.submatrix e e)ᴴ * M.submatrix e e = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

theorem unitary_permutation {X : Type} [Fintype X] [DecidableEq X] (e : Equiv.Perm X) :
    ((e.toPEquiv.toMatrix : Matrix X X ℂ)ᴴ) * e.toPEquiv.toMatrix = 1 := by
  have h : ((e.toPEquiv.toMatrix : Matrix X X ℂ)ᴴ) = e.symm.toPEquiv.toMatrix := by
    ext i j
    simp only [conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_some_iff, Equiv.symm_apply_eq]
    by_cases hi : e j = i
    · simp [hi]
    · simp [hi, Ne.symm hi]
  rw [h, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [one_apply, PEquiv.toMatrix_apply]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateInterface
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stream and resource interfaces of the fixed-exponent transforms -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code

/-- The separate large-domain running-time allowances for the non-elementary commands. -/
structure Clocks where
  route : ℕ → ℕ
  forward : ℕ → ℕ
  inverse : ℕ → ℕ

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeLogSlack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter

/-- Round the ideal label radix up to the least power of two. The rounded value
still lies within a factor of two, including when the ideal radix equals one. -/
theorem exists_interchange_label_power (m : ℝ) (hm : 1 ≤ m) (s : ℕ) (hs : 0 < s) :
    ∃ k : ℕ, m ^ (s : ℝ)⁻¹ ≤ (2 : ℝ) ^ k ∧ m ≤ ((2 : ℝ) ^ k) ^ s ∧
      (2 : ℝ) ^ k ≤ 2 * m ^ (s : ℝ)⁻¹ ∧
      ∀ j < k, (2 : ℝ) ^ j < m ^ (s : ℝ)⁻¹ := by
  classical
  let r := m ^ (s : ℝ)⁻¹
  have hr : 1 ≤ r := Real.one_le_rpow hm (by positivity)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  have hex : ∃ n : ℕ, r ≤ (2 : ℝ) ^ n := ⟨j, hj.le⟩
  let k := Nat.find hex
  have hk : r ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hmin : ∀ i < k, (2 : ℝ) ^ i < r := fun i hi => lt_of_not_ge (Nat.find_min hex hi)
  refine ⟨k, hk, ?_, ?_, hmin⟩
  · have h := pow_le_pow_left₀ (zero_le_one.trans hr) hk s
    have hrpow : r ^ s = m := by
      dsimp [r]
      rw [← Real.rpow_natCast, Real.rpow_inv_rpow (zero_le_one.trans hm) (by positivity)]
    rwa [hrpow] at h
  · cases hk' : k with
    | zero => simpa using (by linarith : (1 : ℝ) ≤ 2 * r)
    | succ n =>
      have hn := hmin n (by omega)
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left hn.le (by norm_num)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective generation of a finite ROM word

A computable family of finite words has one index-to-word program in the
list instruction language compiled by Mathlib's Turing-machine construction.
The emitted list contains the symbols of the word in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open Turing.ToPartrec

/-- A positive terminator allows the instruction language to distinguish the end of
the unary input from another zero marker. -/
noncomputable def unaryInput (i : ℕ) : List ℕ := List.replicate i 0 ++ [1]

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorTM2
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling effectively generated candidates onto P192 tapes

Mathlib's TM2 semantics evaluates a finite expression of stack instructions per
step. Here every push, pop, read, branch and jump is a separate P192 stack-machine
step. A finite set of supported Mathlib labels gives a finite physical control
by retaining only the subexpressions occurring at those labels.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorTM2
open IntegerMultiplication Turing Function
variable {A K Λ σ : Type}

noncomputable abbrev Stmt (A K Λ σ : Type) := TM2.Stmt (fun _ : K => A) Λ σ
noncomputable abbrev Source (A K Λ σ : Type) := TM2.Cfg (fun _ : K => A) Λ σ

variable (M : Λ → Stmt A K Λ σ) (S : Finset Λ)

noncomputable abbrev Site := {q : Option (Stmt A K Λ σ) // q ∈ TM2.stmts M S}

noncomputable abbrev PC := Site M S × σ

noncomputable def ptr (q : Option (Stmt A K Λ σ)) : Site M S := by
  classical
  exact if h : q ∈ TM2.stmts M S then ⟨q,h⟩ else ⟨none,by simp [TM2.stmts]⟩

noncomputable def atSite (q : Site M S) (v : σ) (r : K → List A) : SM.Config A (PC M S) K :=
  ⟨(q,v),r⟩

noncomputable def cfg (x : Source A K Λ σ) : SM.Config A (PC M S) K :=
  atSite M S (ptr M S (x.l.map M)) x.var x.stk

variable [DecidableEq K]

noncomputable def modify (i : K) (a : SM.Action A) : K → SM.Action A :=
  Function.update (fun _ => .skip) i a

/-- Each local variable is part of finite control. All action operands are obtained
from that state and under-head symbols of the stacks. -/
noncomputable def compile : SM.Rule A (PC M S) K := fun (l,v) heads =>
  let go (q : Option (Stmt A K Λ σ)) (w : σ) (acts : K → SM.Action A) :=
    some ((ptr M S q,w),acts)
  match l.val with
  | none => none
  | some code =>
    match code with
    | .push i f q => go q v (modify i (.push (f v)))
    | .peek i f q => go q (f v (heads i)) (fun _ => .skip)
    | .pop i f q => go q (f v (heads i)) (modify i .pop)
    | .load f q => go q (f v) (fun _ => .skip)
    | .branch f q q' => go (if f v then q else q') v (fun _ => .skip)
    | .goto f => go (M (f v)) v (fun _ => .skip)
    | .halt => go none v (fun _ => .skip)

end GeneratorTM2

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExecution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actual four-tape generation from a recursive template search

For fixed code and fixed input index, a halting recursive computation has a
finite generation time and visits a finite number of physical cells. Both
bounds can be charged to the attempted simulation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open IntegerMultiplication Turing Turing.ToPartrec Turing.PartrecToTM2
open GeneratorTM2

noncomputable def sites (c : Code) := PartrecToTM2.codeSupp c .halt

noncomputable abbrev Control (c : Code) := PC PartrecToTM2.tr (sites c)

noncomputable def rule (c : Code) :=
  SM.toTM (compile PartrecToTM2.tr (sites c))

noncomputable abbrev stored (w : List ℕ) := K'.elim (trList w) [] [] []

noncomputable def inputTapes (w : List ℕ) (i : K') := TM.Tape.loaded none (((stored w) i).map some)

noncomputable def initial (c : Code) (w : List ℕ) :
    TM.Config (Option Γ') (SM.PC Γ' (Control c) K') K' :=
  ⟨.inl (cfg PartrecToTM2.tr (sites c) (PartrecToTM2.init c w)).pc,inputTapes w⟩

noncomputable def generated (w out : List ℕ) (i : K') : TM.Tape (Option Γ') :=
  ⟨((stored w i).length : ℤ) - (stored out i).length, SM.display (stored out i)⟩

noncomputable def finalCfg (c : Code) (w out : List ℕ) :
    TM.Config (Option Γ') (SM.PC Γ' (Control c) K') K' :=
  ⟨.inl (cfg PartrecToTM2.tr (sites c) (PartrecToTM2.halt out)).pc,generated w out⟩

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorBounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective strict call-count comparisons and their physical search cost -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open IntegerMultiplication Turing.ToPartrec

/-- A finite template's call count per input is `calls/width`. A target exponent
`num/den` is tested entirely by powering integers. -/
noncomputable def contractionTest (calls width arity num den : ℕ) :=
  decide (calls ^ den < width ^ den * arity ^ num)

theorem contractionTest_correct (calls width arity num den : ℕ) (hw : 0 < width) (hd : 0 < den) :
    contractionTest calls width arity num den = true ↔
      (calls : ℝ) / width < (arity : ℝ) ^ ((num : ℝ) / den) := by
  have wpos : 0 < (width : ℝ) := by exact_mod_cast hw
  have dpos : 0 < (den : ℝ) := by exact_mod_cast hd
  have scale : ((arity : ℝ) ^ ((num : ℝ) / den)) ^ den = (arity : ℝ) ^ num := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ dpos.ne',Real.rpow_natCast]
  unfold contractionTest
  rw [decide_eq_true_eq,div_lt_iff₀ wpos]
  have iffPow := pow_lt_pow_iff_left₀ (Nat.cast_nonneg (α := ℝ) calls)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg arity) ((num : ℝ) / den)) wpos.le) hd.ne'
  rw [← iffPow,mul_pow,scale,mul_comm]
  exact_mod_cast Iff.rfl

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact erase-and-rewind trace on a marked visited interval. Static tracks
(such as previously installed fences) are carried unchanged. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Reset

open IntegerMultiplication IntegerMultiplication.TM

inductive Phase
  | seekLeft | erase | rewind | done

noncomputable def Phase.code : Phase → Bool × Bool
  | .seekLeft => (false, false)
  | .erase => (false, true)
  | .rewind => (true, false)
  | .done => (true, true)

noncomputable instance instFinitePhase : Finite Phase := Finite.of_injective Phase.code (by
  intro x y
  cases x <;> cases y <;> simp [Phase.code])

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def direction (right : Bool) : Move := if right then .right else .left

end Uniform.FenceInit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterFrontier
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recording visited tape intervals during execution

Each simulated transition takes two physical transitions. The first updates the
data track, clears each endpoint being crossed, and moves every head. The second
sets the carried endpoint bits at the new heads. Origin bits and the fixed track
are preserved at every address. No extra tape is scanned.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Frontier

open IntegerMultiplication TM Reset

variable {A F Q I : Type}

noncomputable def extendLeft (lo : I → ℤ) (y : Config A Q I) (i : I) := min (lo i) (y.tape i).pos

noncomputable def extendRight (hi : I → ℤ) (y : Config A Q I) (i : I) := max (hi i) (y.tape i).pos

end Frontier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterParallel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running independent scratch routines on all physical tapes

The finite state keeps one local control state per tape. Finished heads
remain still while the other heads finish. A common upper bound on the
individual running times therefore bounds the entire physical trace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Parallel

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def action (m : Rule A Q Unit) (q : Q) (v : A) : Q × A × Move :=
  match m q (fun _ => v) with
  | none => (q, v, .stay)
  | some (q', ops) => (q', ops ())

noncomputable def rule [Fintype I] (m : I → Rule A Q Unit) : Rule A (I → Q) I := fun q v =>
  if ∀ i, ((m i) (q i) (fun _ => v i)).isNone then none
  else some (fun i => (action (m i) (q i) (v i)).1,
             fun i => (action (m i) (q i) (v i)).2)

end Uniform.Parallel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential fixed-tape machines

When the first rule halts, a single transition preserves all symbols and head
positions and enters the second machine. Both phases use the same tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

variable {A Q R I : Type}

/-- Tag a control state while leaving each physical tape intact. -/
noncomputable def relabel {S T : Type} (f : S → T) (c : TM.Config A S I) : TM.Config A T I :=
  ⟨f c.pc, c.tape⟩

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramReindex
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CNumbering arbitrary finite controls for the candidate interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal.Reindex

open IntegerMultiplication
open TapeSequence (relabel)

variable {A Q R I : Type}

/-- Number the states and place the designated entry in the first program-table row. -/
noncomputable def numbering {n : ℕ} (e : Q ≃ Fin n) (start : Q) : Q ≃ Fin n :=
  e.trans (Equiv.swap (e start) ⟨0,Nat.zero_lt_of_lt (e start).isLt⟩)

@[simp] theorem numbering_start {n : ℕ} (e : Q ≃ Fin n) (start : Q) :
    numbering e start start = ⟨0,Nat.zero_lt_of_lt (e start).isLt⟩ := by
  simp [numbering]

@[simp] theorem inverse_relabel (e : Q ≃ R) (x : TM.Config A Q I) :
    relabel e.symm (relabel e x) = x := by simp [relabel]

end Universal.Reindex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMDigits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the little-endian numerals emitted by the Mathlib TM2 generator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorROM
open Turing.PartrecToTM2

noncomputable def digitsValue : List Γ' → ℕ
  | [] => 0
  | g :: more => (if g = .bit1 then 1 else 0) + 2 * digitsValue more

end GeneratorROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROM
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-control decoder for generated candidate ROMs

The generator's main stack emits a Mathlib `trList` of natural numbers. A fixed
two-tape transducer reads their little-endian digits and separators. Its two
finite registers keep the residue and place value modulo the alphabet size.
Each separator writes one literal target letter. A final backwards scan puts the
output head at zero. The source tape is read-only and may begin at any address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorROM
open IntegerMultiplication TM Turing.PartrecToTM2
open scoped Fin.NatCast Fin.CommRing

variable {C D : Type} {M : ℕ}

/-- Numerical registers at the left-to-right scan phase; the other phases rewind or halt. -/
noncomputable abbrev Control (M : ℕ) := (Fin (M+1) × Fin (M+1)) ⊕ Bool

noncomputable abbrev scan (a w : Fin (M+1)) : Control M := .inl (a,w)
noncomputable abbrev returning : Control M := .inr false
noncomputable abbrev done : Control M := .inr true

noncomputable def issue (q : Control M) (a b : D) (m n : Move) :
    Option (Control M × (Bool → D × Move)) :=
  some (q, fun i => if i then (b,n) else (a,m))

/-- This rule is fixed once the source decoder and literal target alphabet are fixed.
Tape false reads the list of numerals; tape true accumulates the output word. -/
noncomputable def rule [DecidableEq D] (enum : C ≃ Fin (M+1)) (read : D → Option Γ') (out : C → D)
    (blank : D) : Rule D (Control M) Bool := fun q heads =>
  let a := heads false
  let b := heads true
  match q with
  | .inl (s,w) =>
    match read a with
    | some .bit0 => issue (scan s (w+w)) a b .right .stay
    | some .bit1 => issue (scan (s+w) (w+w)) a b .right .stay
    | some .cons => issue (scan 0 1) a (out (enum.symm s)) .right .right
    | _ => issue returning a b .stay .left
  | .inr false =>
    if b = blank then issue done a b .stay .right else issue returning a b .stay .left
  | .inr true => none

/-- Actual literal symbols are at absolute coordinates zero through the word length minus one. -/
noncomputable def contents (blank : D) (xs : List D) : ℤ → D := (Tape.loaded blank xs).view

noncomputable def Reads (read : D → Option Γ') (f : ℤ → D) (p : ℤ) (s : List Γ') :=
  ∀ i : ℕ, read (f (p+i)) = s[i]?

section
variable [DecidableEq D] (enum : C ≃ Fin (M+1)) (read : D → Option Γ') (out : C → D) (blank : D)

noncomputable abbrev encoded (c : C) := (enum c).val

end
end GeneratorROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev GenControl (c : Code) := SM.PC Γ' (Generator.Control c) K'

noncomputable section
open scoped Classical

noncomputable def decoderEntry (M : ℕ) : GeneratorROM.Control M := .inl (0,1)

end
end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical preparation of the generator's unary input

The two-tape adapter copies the index marks and appends the encoded positive
terminator. A reverse scan on the read-only source restores both heads to
their initial positions. The source word may start at any absolute address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Input
open IntegerMultiplication TM

inductive Control where
  | copy | last | turn | rewind | done
  deriving DecidableEq

noncomputable instance instFiniteControl : Finite Control := Finite.of_injective
  (fun q : Control => match q with
    | .copy => (0 : Fin 5) | .last => 1 | .turn => 2 | .rewind => 3 | .done => 4)
  (by intro x y h; cases x <;> cases y <;> simp_all)

variable {D : Type}

noncomputable def word (cons one : D) (j : ℕ) := List.replicate j cons ++ [one,cons]

noncomputable def issue (r : Bool → D) (q : Control) (a b : Move) (v : D) :
    Option (Control × (Bool → D × Move)) :=
  some (q,fun | false => (r false,a) | true => (v,b))

noncomputable def rule [DecidableEq D] (mark cons one : D) : Rule D Control Bool
  | .copy, r => if r false = mark then issue r .copy .right .right cons
                 else issue r .last .stay .right one
  | .last, r => issue r .turn .stay .left cons
  | .turn, r => issue r .rewind .left .left (r true)
  | .rewind, r => if r false = mark then issue r .rewind .left .left (r true)
                   else issue r .done .right .right (r true)
  | .done, _ => none

/-- Source head at the front of the unary input, translated to an arbitrary address. -/
noncomputable def source (blank mark : D) (H : ℤ) (j : ℕ) : Tape D :=
  ⟨H,(Tape.loaded blank (List.replicate j mark)).view⟩

noncomputable def pair (q : Control) (s d : Tape D) : Config D Control Bool :=
  ⟨q,fun | false => s | true => d⟩

end Generator.Input

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorOneHot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform arithmetic for a one-hot alphabet block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.OneHot

/-- Output digit of the block for the symbol of rank `rank`. -/
noncomputable def encode (rank blank j : ℕ) : ℕ := if rank ≠ blank ∧ j = rank then 2 else 0

/-- The index of the first mark, with the blank rank as the default. -/
noncomputable def decode (blank : ℕ) (digits : List ℕ) : ℕ :=
  let i := digits.idxOf 2
  if i < digits.length then i else blank

end Generator.OneHot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorFunction
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable representations of the finite arrays in a serialized controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

variable {X R S : Type} [Primcodable X] [Primcodable R] [Primcodable S]

/-- Enumerate a variable number of computed entries in order. -/
theorem computable_rangeMap {n : X → ℕ} {f : X → ℕ → S} (hn : Computable n) (hf : Computable₂ f) :
    Computable fun x => (List.range (n x)).map (f x) := by
  have h := Computable.nat_rec hn (Computable.const ([] : List S))
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply h.of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ n ih => simp only [List.range_succ,List.map_append,List.map_singleton,ih]

/-- Apply an indexed computable operation to a variable array. -/
theorem computable_map {xs : X → List R} {f : X → R → S} {fallback : X → R}
    (hx : Computable xs) (hf : Computable₂ f) (he : Computable fallback) :
    Computable fun x => (xs x).map (f x) := by
  have entries := Computable.option_getD
    (Computable.list_getElem?.comp (hx.comp (Computable.fst (α := X) (β := ℕ))) Computable.snd)
    (he.comp Computable.fst)
  have h := computable_rangeMap (Computable.list_length.comp hx) (hf.comp Computable.fst entries).to₂
  apply h.of_eq
  intro x
  apply List.ext_getElem <;> simp
  intro i hi
  simp [hi]

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable ranks for every state of the fixed-width alphabet simulator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open IntegerMultiplication

namespace Phase

noncomputable abbrev Actions := List (ℕ × ℕ)
noncomputable abbrev State := (ℕ × List ℕ) ⊕ (ℕ × Actions × ℕ × ℕ) ⊕
  (ℕ × List (List ℕ) × ℕ) ⊕ (ℕ × List ℕ × ℕ)

noncomputable abbrev ready (q : ℕ) (a : List ℕ) : State := .inl (q,a)
noncomputable abbrev work (q : ℕ) (o : Actions) (m j : ℕ) : State := .inr (.inl (q,o,m,j))
noncomputable abbrev read (q : ℕ) (b : List (List ℕ)) (j : ℕ) : State := .inr (.inr (.inl (q,b,j)))
noncomputable abbrev rewind (q : ℕ) (a : List ℕ) (j : ℕ) : State := .inr (.inr (.inr (q,a,j)))

end Phase
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseLists
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable operations on the read buffer of the alphabet controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

variable {X R S T : Type} [Primcodable X] [Primcodable R] [Primcodable S] [Primcodable T]

namespace PhaseLists

/-- Update one column of the pending reads. -/
noncomputable def stash (j : ℕ) (buf : List (List ℕ)) (read : List ℕ) : List (List ℕ) :=
  List.zipWith (fun row v => row.set j v) buf read

end PhaseLists
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseRead
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable read-block transition of the fixed-width controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase

open IntegerMultiplication

/-- Store the current track symbols and advance. On the last column the decoder
turns each buffered block into a cached symbol and the controller starts rewinding. -/
noncomputable def execRead (w blank : ℕ) (r : List ℕ) (v : ℕ × List (List ℕ) × ℕ) : State × Actions :=
  let buf := PhaseLists.stash v.2.2 v.2.1 r
  let next := bif decide (v.2.2+1 < w) then read v.1 buf (v.2.2+1)
    else rewind v.1 (buf.map (OneHot.decode blank)) 0
  (next, r.map fun t => (t,2))

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseWork
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical write, align, and rewind transitions of the one-hot simulator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open IntegerMultiplication

/-- During the two alignment sweeps, the physical head moves left or stays put. -/
noncomputable def alignMove (mode direction : ℕ) : ℕ :=
  if mode = 1 then (if direction = 2 then 1 else 0)
  else (if direction = 0 then 0 else 1)

/-- Advance one write or alignment cell, resetting the read buffers after the second alignment. -/
noncomputable def execWork (w ni blank : ℕ) (r : List ℕ) (v : ℕ × Actions × ℕ × ℕ) : State × Actions :=
  let (q, o, m, j) := v
  let state := if j + 1 < w then work q o m (j+1)
    else if m = 0 then work q o 1 0
    else if m = 1 then work q o 2 0
    else read q (List.replicate ni (List.replicate w 0)) 0
  let ops := if m = 0 then o.map (fun p => (OneHot.encode p.1 blank j, 2))
    else List.zipWith (fun p d => (d, alignMove m p.2)) o r
  (state, ops)

/-- Rewind all tracks simultaneously, restoring the cached-symbol state at the block boundary. -/
noncomputable def execRewind (w : ℕ) (r : List ℕ) (v : ℕ × List ℕ × ℕ) : State × Actions :=
  let (q, a, j) := v
  (if j + 1 < w then rewind q a (j+1) else ready q a, r.map (fun d => (d,0)))

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlphabetRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a varying finite source alphabet to one computable ROM family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open IntegerMultiplication
variable {A Q : ℕ → Type} {I : Type}
variable (blank : ∀ x, A x)
  (rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  (hrws : Computable₂ rows)

noncomputable def scan (w b : ℕ) (r : List ℕ) :
    (ℕ × List (List ℕ) × ℕ) ⊕ (ℕ × List ℕ × ℕ) → Option (State × Actions) :=
  Sum.elim (fun v => some (execRead w b r v)) (fun v => some (execRewind w r v))

noncomputable def active (w ni b : ℕ) (r : List ℕ) :
    (ℕ × Actions × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × ℕ) ⊕ (ℕ × List ℕ × ℕ) → Option (State × Actions) :=
  Sum.elim (fun v => some (execWork w ni b r v)) (scan w b r)

set_option quotPrecheck false

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStackFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numeric transitions of the two-phase stack compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.StackRows

/-- Actions have ranks `skip=0`, `pop=1` and `push(a)=2+rank(a)`. The
instruction rank equals the movement rank plus three times the new letter rank. -/
noncomputable def first (act top : ℕ) : ℕ :=
  if act=0 then 1+3*top else if act=1 then (if top=0 then 1 else 2) else 3*top

noncomputable def second (act top : ℕ) : ℕ := 1+3*(if 2 ≤ act then act-1 else top)

end Generator.StackRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transitions for the public output compactor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows

noncomputable def scanCount (w : ℕ) := 3^w*w

noncomputable def scanState (w buf j : ℕ) := j + w*buf + 2
noncomputable def emitState (w d : ℕ) := scanCount w+d+2
noncomputable def backState (w j : ℕ) := scanCount w+(3+j)+2

/-- Two tape instructions, in source then destination order. -/
noncomputable def operations (src dst srcMove dstMove : ℕ) :=
  (srcMove+3*src) + 12*(dstMove+3*dst)

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExpandFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition formulas for public input expansion -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.ExpandRows

/-- Command tuple for the two tapes. Each command has three possible movements
per letter, and the first tape supplies the least significant digit. -/
noncomputable def commands (src dst s d : ℕ) := (s+3*src) + 12*(d+3*dst)

noncomputable def embedDigit (k : ℕ) := if k=0 then 0 else k+1

noncomputable def rowCore (size w bit0 bit1 sep : ℕ) (enc : ℕ × ℕ → ℕ) (q src dst : ℕ) :
    Option (ℕ × ℕ) :=
  let p := q-3
  let bound := size*w
  let parsed := if src=1 then sep else if src=2 then bit0 else bit1
  if q=0 then
    if src=0 then some (1, commands src dst 0 1)
    else some (w*parsed+3, commands src dst 2 1)
  else if q=1 then
    if src=0 then some (2, commands src dst 2 1)
    else some (bound+3, commands src dst 0 1)
  else if q=2 then none
  else if p < bound then
    some (if p%w+1 < w then q+1 else 0, commands src (embedDigit (enc (p/w,p%w))) 1 2)
  else some (if p-bound+1 < w then q+1 else 1, commands src dst 1 0)

end Generator.ExpandRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

open IntegerMultiplication TM

variable {G H A I J : Type}

noncomputable abbrev Rows := ℕ → ℕ × ℕ → Option (ℕ × ℕ)

end Generator.Routing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlignRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows of the output-head alignment wrapper -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Alignment

open IntegerMultiplication TM Routing

variable {A I : Type}

noncomputable def runTag (q b : ℕ) := b + 2*q + 2
noncomputable def unwindTag (q b : ℕ) := q*2 + b + 2

noncomputable def stationary (r : Option I → A) (k : I) : A × Move := (r (some k),.stay)

noncomputable def signedRead (r b : ℕ) := b + 2*r

end Generator.Alignment

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses of compiler locations in a finite list

Different occurrences of the same compiler location denote one state. An injective
encoding of locations gives a numbering by positions in the deduplicated list of
codes. Both lookup directions depend primitively recursively on that list.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SyntaxAddress

variable {T N : Type} [DecidableEq N]

noncomputable def read (codes : List N) (i : ℕ) : Option N := codes.dedup[i]?

end Generator.SyntaxAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxNumbering
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Program-dependent pointer and register numbers for the P192 compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication Generator.SyntaxAddress

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

/-- Register operand of a push, pop or look; all other instructions contribute zero. -/
noncomputable def touchedKey (k : ℕ) : ℕ :=
  let fields := (Encodable.decode (α := List ℕ) k).getD []
  let tag := fields.getD 0 0
  if 1 ≤ tag ∧ tag ≤ 3 then fields.getD 1 0 else 0

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxTransition
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical transitions of the structured-program compiler

A row stores the next site and at most one stack change. Stack zero carries
return addresses, and stack `i+1` is the source program's register `i`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Transition

open IntegerMultiplication

noncomputable def fields (n : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) n).getD []

variable {A : Type} [Fintype A] (letter : A ↪ ℕ) (U : List (Prog.Loc A))

/-- Codes of look symbols in exactly the order used in each source instruction. -/
noncomputable def options : List (Option ℕ) := Prog.options.map (Option.map letter)

noncomputable def register (k : Prog.Ix U) : ℕ := k.elim 0 fun i => i.val + 1

open _root_.OAI.Computability.IntegerMultiplication.Prog (pc)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ix)

end GeneratorSyntax.Transition

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaRelease
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective protected-search candidates, including slow parameter guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code GeneratorSyntax Filter

variable {P : Type} [Primcodable P]

noncomputable def arenaAt (A : ℕ → ℕ) (n : ℕ) := 21*n+A n

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassHermite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def leftPart {X : Type*} {m n : ℕ} (x : Fin (m+n) → X) : Fin m → X :=
  x ∘ Fin.castAdd n

noncomputable def rightPart {X : Type*} {m n : ℕ} (x : Fin (m+n) → X) : Fin n → X :=
  x ∘ Fin.natAdd m

theorem append_parts {X : Type*} {m n : ℕ} (x : Fin (m+n) → X) :
    Fin.append (leftPart x) (rightPart x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,
    Fin.append_right, leftPart, rightPart, Function.comp_apply]

@[simp] theorem leftPart_append {X : Type*} {m n : ℕ} (x : Fin m → X) (y : Fin n → X) :
    leftPart (Fin.append x y) = x := by funext i; exact Fin.append_left ..

@[simp] theorem rightPart_append {X : Type*} {m n : ℕ} (x : Fin m → X) (y : Fin n → X) :
    rightPart (Fin.append x y) = y := by funext i; exact Fin.append_right ..

end Plan
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCharged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

open OAI.LinearAlgebra.FiniteFourier Matrix Finset
noncomputable section

noncomputable abbrev F := ZMod 2

end
end KernelPass.Charged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEndpointCross
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- An additive isomorphism of exponent-ℓ modules is linear over ZMod ℓ. -/
noncomputable def linear {ℓ : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod ℓ) X] [Module (ZMod ℓ) Y] (e : X ≃+ Y) : X ≃ₗ[ZMod ℓ] Y where
  toAddEquiv := e
  map_smul' := ZMod.map_smul e

noncomputable def bridgeAdd {H P S T U : Type*}
    [AddCommGroup H] [AddCommGroup P] [AddCommGroup S] [AddCommGroup T] [AddCommGroup U]
    (s : S ≃+ P × U) (t : T ≃+ H × U) : P × T ≃+ H × S where
  toEquiv := endpointBridgeEquiv s.toEquiv t.toEquiv
  map_add' x y := by
    apply Prod.ext
    · change (t (x.2+y.2)).1 = (t x.2).1 + (t y.2).1
      rw [map_add t]; rfl
    · change s.symm (x.1 + y.1, (t (x.2 + y.2)).2) = _
      rw [map_add t]
      exact map_add s.symm (x.1,(t x.2).2) (y.1,(t y.2).2)

end
end KernelEndpointCross

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding the child calls by incidences of the rectangle family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Finset
open scoped BigOperators

variable {A : ℕ} {L W J F C : Type} [Fintype L] [Fintype W] [Fintype J] [Fintype F] [Fintype C]
variable [DecidableEq L] [DecidableEq W]

omit [DecidableEq W] in
theorem side_cost (side : F → Finset L) (work : F → L → ℕ) (d n : ℕ)
    (hd : ∀ f v, v ∈ side f → work f v ≤ d)
    (hn : ∀ v, (univ.filter fun f => v ∈ side f).card ≤ n) :
    (∑ f, ∑ v ∈ side f, work f v) ≤ d * (Fintype.card L * n) := by
  calc
    _ ≤ ∑ f, ∑ v ∈ side f, d := sum_le_sum fun f _ => sum_le_sum fun v hv => hd f v hv
    _ = ∑ v : L, ∑ f, if v ∈ side f then d else 0 := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : L, d*n := sum_le_sum fun v _ => by
      simpa [Finset.sum_ite, Nat.mul_comm d] using Nat.mul_le_mul_right d (hn v)
    _ = _ := by simp [Nat.mul_left_comm]

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRowIndices _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer generation of the repair period

The period used by the binary repair pencil is a power of two. Its
logarithm can be generated with integer square tests and rational
rounding before the pencil is searched. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilSearch

open OAI.LinearAlgebra.FiniteFourier

theorem exists_square_ge (n : ℕ) : ∃ k : ℕ, n ≤ k ^ 2 :=
  ⟨n + 1, by nlinarith⟩

/-- Least integer radius whose square covers the supplied count. -/
noncomputable def ceilSqrt (n : ℕ) : ℕ := Nat.find (exists_square_ge n)

theorem ceilSqrt_eq (n : ℕ) : ceilSqrt n = ⌈Real.sqrt n⌉₊ := by
  apply le_antisymm
  · apply Nat.find_min'
    have h := (Real.sqrt_le_iff.mp (Nat.le_ceil (Real.sqrt n))).2
    exact_mod_cast h
  · apply Nat.ceil_le.mpr
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast Nat.find_spec (exists_square_ge n)⟩

/-- The paper's binary count window, with integer radius and exact rational endpoints. -/
noncomputable def clockDegree (m : ℕ) : ℕ :=
  let r : ℕ := ceilSqrt (2 * m * Nat.clog 2 (2 * m))
  let mean : ℚ := (m : ℚ) / 2
  (⌈mean + r⌉ - ⌊mean - r⌋).toNat

theorem clockDegree_eq (m : ℕ) : clockDegree m = repairWindowDegree 2 m := by
  let r := ceilSqrt (2 * m * Nat.clog 2 (2 * m))
  have hr : repairWindowRadius 2 m = r := by
    simp only [r, repairWindowRadius, repairWindowR, Nat.reduceSub, one_mul, ceilSqrt_eq,
      Nat.cast_mul, Nat.cast_ofNat]
  have hm : repairWindowMean 2 m = ((m : ℚ) / 2 : ℚ) := by
    norm_num [repairWindowMean]
  rw [repairWindowDegree, repairWindowUpper, repairWindowLower, hm, hr]
  simp only [clockDegree, r, ← Rat.cast_natCast (α := ℝ), ← Rat.cast_add, ← Rat.cast_sub,
    Rat.ceil_cast, Rat.floor_cast]

/-- Exponent of the least binary clock period covering the interpolation degree. -/
noncomputable def clockExponent (m : ℕ) : ℕ := Nat.clog 2 (max 2 (clockDegree m))

theorem clockExponent_eq (m : ℕ) :
    clockExponent m = Nat.clog 2 (max 2 (repairWindowDegree 2 m)) := by
  rw [clockExponent, clockDegree_eq]

theorem degree_le_clockPeriod (m : ℕ) : repairWindowDegree 2 m ≤ 2 ^ clockExponent m := by
  rw [clockExponent_eq]
  exact (le_max_right _ _).trans (Nat.le_pow_clog (by decide) _)

/-- One extension exponent supplies roots for both the clock and the check nodes. -/
noncomputable def extensionExponent (d W : ℕ) : ℕ := max d (Nat.clog 2 W)

theorem extensionExponent_clock (d W : ℕ) : d ≤ extensionExponent d W + 1 :=
  (le_max_left _ _).trans (Nat.le_succ _)

theorem extensionExponent_nodes (d W : ℕ) : W ≤ 2 ^ (extensionExponent d W + 1) :=
  (Nat.le_pow_clog (by decide) W).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_right d _).trans (Nat.le_succ _)))

end PencilSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelRepairSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

variable {R : Type*} [CommRing R] {W s : ℕ}

noncomputable abbrev CheckIndex (s : ℕ) := Fin s ⊕ Fin s
noncomputable abbrev Table (R : Type*) (s : ℕ) := Matrix (CheckIndex s) (CheckIndex s) R

/-- Gather the predicted and original syndromes. -/
noncomputable def gather (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) :
    Matrix (CheckIndex s) (Fin W) R :=
  fun c w => Sum.elim (fun i => H i w * p w) (fun i => H i w) c

/-- Subtract the predicted correction, then add the corrected target. -/
noncomputable def scatter (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) :
    Matrix (Fin W) (CheckIndex s) R :=
  fun w => Sum.elim (fun i => -p w * H i w) (fun i => H i w)

theorem gather_mulVec (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) (x : Fin W → R) :
    gather p H *ᵥ x = Sum.elim (H *ᵥ (p * x)) (H *ᵥ x) := by
  funext c
  cases c with
  | inl i => simp [gather, Matrix.mulVec, dotProduct, mul_assoc]
  | inr i => rfl

theorem scatter_mulVec (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R)
    (x : CheckIndex s → R) (i : Fin W) :
    (scatter p H *ᵥ x) i = -p i * (Hᵀ *ᵥ x ∘ Sum.inl) i + (Hᵀ *ᵥ x ∘ Sum.inr) i := by
  simp [scatter, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum,
    mul_assoc]

/-- The discrepancy compensated by the table at one frequency. -/
noncomputable def discrepancy (u z : R) (p : Fin W → R) : Matrix (Fin W) (Fin W) R :=
  diagonal (fun i => z - (p i - u * (p i ^ 3 - p i)))

/-- Encode the Hermite identity as a single matrix equation. This is a
finite condition on the table entries, independent of the input rows. -/
theorem exists_certificate {u z : R} (hu : u * (2 : R) = 1) (hz : z ^ 2 = 1)
    (p : Fin W → R) (nodes : Fin W → R) (hnodes : Pairwise fun i j => IsUnit (nodes i - nodes j))
    (J : Finset (Fin W)) (hj : J.card ≤ s) (hok : ∀ i ∉ J, p i = z) :
    ∃ t : Table R s, scatter p (repairCheck nodes s) * t * gather p (repairCheck nodes s) =
      discrepancy u z p := by
  have hu' : u * ((2 : ℕ) : R) = 1 := by simpa using hu
  obtain ⟨T, hT⟩ := exists_fullRateHermiteRepair nodes hnodes hu' (fun _ : Unit => z)
    (fun _ => hz) (fun _ => p) (fun _ => J) (fun _ => hj) (fun _ => hok)
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin s) R R
  let M := e.symm.toLinearMap.comp ((T ()).comp e.toLinearMap)
  refine ⟨LinearMap.toMatrix' M, Matrix.ext_iff_mulVec.mpr ?_⟩
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, gather_mulVec, LinearMap.toMatrix'_mulVec]
  funext i
  rw [scatter_mulVec, discrepancy, Matrix.mulVec_diagonal]
  have h := hT () x i
  dsimp only at h
  let H := repairCheck nodes s
  let t := T () (H *ᵥ (p * x), H *ᵥ x)
  change -p i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i = _ * x i
  change (p i - u * (p i^3 - p i)) * x i - p i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i = z * x i at h
  linear_combination h

end RepairSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

open OAI.LinearAlgebra.FiniteFourier Matrix

noncomputable abbrev Clock (h b : ℕ) := Fin h → Fin b

variable {a m h b : ℕ}

noncomputable instance instEncodableZModOfNatNat_solutions_p0 : Encodable (ZMod 2) := inferInstanceAs (Encodable (Fin 2))

end PencilSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelRepairBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

open OAI.LinearAlgebra.FiniteFourier

noncomputable instance instEncodableZModOfNatNat_solutions_p1 : Encodable (ZMod 2) := inferInstanceAs (Encodable (Fin 2))

noncomputable def rowCount (m h b : ℕ) : ℕ := 2^m * b^h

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

open OAI.LinearAlgebra.FiniteFourier

noncomputable def clockPeriod (m : ℕ) : ℕ := 2 ^ clockExponent m
noncomputable def clockDigits (m : ℕ) : ℕ := (clockPeriod m + 1) ^ (m * 2)
noncomputable def batchWidth (m : ℕ) : ℕ := rowCount m (clockDigits m) (clockPeriod m)
noncomputable def batchChecks (m : ℕ) : ℕ := batchWidth m / (2*m^3)
noncomputable def batchExponent (m : ℕ) : ℕ := extensionExponent (clockExponent m) (batchWidth m)

noncomputable instance instNeZeroNatClockPeriod (m : ℕ) : NeZero (clockPeriod m) := ⟨by unfold clockPeriod; positivity⟩

theorem clockPeriod_eq (m : ℕ) : clockPeriod m = countPencilOrder 2 m := by
  simp only [clockPeriod, countPencilOrder, clockExponent_eq]

theorem two_le_batchWidth {m : ℕ} (hm : 2 ≤ m) : 2 ≤ batchWidth m := by
  have hb : 0 < clockPeriod m ^ clockDigits m := by
    unfold clockPeriod
    positivity
  have hw : 2^m ≤ 2^m * clockPeriod m ^ clockDigits m := Nat.le_mul_of_pos_right _ hb
  exact (Nat.le_self_pow (by omega : m ≠ 0) 2).trans hw

end PencilSearch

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

noncomputable abbrev labels (L b : ℕ) := (2^b)^L
noncomputable abbrev expandedWidth (m : ℕ) := batchWidth m * 2^(batchExponent m)
noncomputable abbrev expandedChecks (m : ℕ) := batchChecks m * 2^(batchExponent m)
noncomputable abbrev axes (m D : ℕ) := 2*(m+D-1)

noncomputable def stageBound (L b m D : ℕ) : ℕ :=
  2*D*expandedWidth m * (2*labels L b*(1+b)^L + m*(2^L*(2^b)^(L/2)))

noncomputable def callBound (L b m D stage : ℕ) : ℕ :=
  4*clockPeriod m*stage + 4*labels L b*expandedChecks m*axes m D

/-- The identified row degree factors out of the entire call count,
including both conversions of the two check banks. -/
theorem calls_le_budget {L b m D stage calls : ℕ}
    (hs : stage ≤ stageBound L b m D) (hc : calls ≤ callBound L b m D stage) :
    calls ≤ 2^(batchExponent m) * primeKernelCallBudget 2 L b m D (batchWidth m) := by
  let R := batchWidth m
  let H := 2^(batchExponent m)
  let A := axes m D
  let N := labels L b
  let I := 2*N*(1+b)^L + m*(2^L*(2^b)^(L/2))
  rw [stageBound] at hs
  change stage ≤ 2*D*(R*H)*I at hs
  rw [callBound, clockPeriod_eq] at hc
  change calls ≤ 4*countPencilOrder 2 m*stage + 4*N*(R/(2*m^3)*H)*A at hc
  change calls ≤ H * (((2+2)*countPencilOrder 2 m) * (2*2*D*R)*I + 4*(R/(2*m^3))*A*N)
  have hp := Nat.mul_le_mul_left (4*countPencilOrder 2 m) hs
  have hrow : 2*D*(R*H)*I ≤ H*(2*2*D*R)*I := by
    have hh : 2*D*R*H ≤ 2*(2*D*R*H) := by omega
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right I hh
  calc
    calls ≤ _ := hc
    _ ≤ 4*countPencilOrder 2 m*(2*D*(R*H)*I) + 4*N*(R/(2*m^3)*H)*A :=
      Nat.add_le_add_right hp _
    _ ≤ 4*countPencilOrder 2 m*(H*(2*2*D*R)*I) + 4*N*(R/(2*m^3)*H)*A := by gcongr
    _ = _ := by ring

/-- Every stage and total call count satisfying the compiled bounds meet
the strict target for this single choice of label length, alphabet, and
query count, uniformly in the allowed common-space dimension. -/
theorem exists_parameters {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ L b m : ℕ, 2 ≤ L ∧ 1 ≤ b ∧ 2 ≤ m ∧ m ≡ 1 [MOD 2] ∧
      ∀ D : ℕ, 1 ≤ D → D ≤ 1+(1+L*2^b)^(2-1) →
      ∀ stage calls : ℕ, stage ≤ stageBound L b m D → calls ≤ callBound L b m D stage →
        (calls : ℝ)/(labels L b * expandedWidth m : ℕ) < (axes m D : ℝ)^θ := by
  obtain ⟨L,b,m,hL,hb,hm,hmod,h⟩ := exists_primeKernelCallBudget_lt (by decide : 2 ≤ 2) hθ
  refine ⟨L,b,m,hL,hb,hm,hmod,?_⟩
  intro D hD hDr stage calls hs hc
  have h := h D hD hDr (batchWidth m) (2^(batchExponent m))
    (by have := two_le_batchWidth hm; omega) (by positivity)
  have hrows : labels L b * expandedWidth m =
      2^batchExponent m * batchWidth m * (2^b)^L := by unfold labels expandedWidth; ring
  rw [hrows]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast calls_le_budget hs hc)
    (by positivity)) h

end KernelPassSaving

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelRepairCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational component rows of the generated Hermite correction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RepairCoordinates

open Matrix RepairSearch

variable {R : Type*} [CommRing R] {W s a : ℕ}

theorem gather_matrix (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) :
    gather p H = fromRows (H * diagonal p) H := by
  ext (i|i) j <;> simp [gather, Matrix.mul_diagonal]

theorem scatter_matrix (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) :
    scatter p H = fromCols (-(diagonal p * Hᵀ)) Hᵀ := by
  ext i (j|j) <;> simp [scatter, Matrix.diagonal_mul]

theorem discrepancy_matrix (u z : R) (p : Fin W → R) :
    discrepancy u z p =
      diagonal (fun _ => z) - (diagonal p - diagonal (fun _ => u) *
      (diagonal p * (diagonal p * diagonal p) - diagonal p)) := by
  simp only [mul_sub, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [discrepancy, hij]
  ring

/-- The four quadrants of the compressed table implement the cubic residual,
expressed with ordinary matrix addition and multiplication. -/
theorem certificate_matrix (u z : R) (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R)
    (t : Table R s) (ht : scatter p H * t * gather p H = discrepancy u z p) :
    let B := diagonal p
    B - diagonal (fun _ => u) * (B * (B * B) - B) -
      B * Hᵀ * (t.toBlocks₁₁ * (H * B) + t.toBlocks₁₂ * H) +
      Hᵀ * (t.toBlocks₂₁ * (H * B) + t.toBlocks₂₂ * H) = diagonal (fun _ => z) := by
  dsimp only
  rw [scatter_matrix, gather_matrix, Matrix.mul_assoc, ← fromBlocks_toBlocks t,
    fromBlocks_mul_fromRows, fromCols_mul_fromRows, discrepancy_matrix, Matrix.neg_mul] at ht
  rw [eq_sub_iff_add_eq] at ht
  rw [← ht]
  abel

open PencilSearch OAI.LinearAlgebra.FiniteFourier

end RepairCoordinates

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

open PencilSearch RepairCoordinates

noncomputable abbrev basisWidth (m : ℕ) := batchWidth m * 2^(batchExponent m)
noncomputable abbrev basisChecks (m : ℕ) := batchChecks m * 2^(batchExponent m)

end KernelPass.Plan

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

theorem primrec_ball {X : Type*} [Primcodable X] {n : X → ℕ} {P : X → ℕ → Prop}
    (hn : Primrec n) (hp : PrimrecPred (fun t : X × ℕ => P t.1 t.2)) :
    PrimrecPred (fun x => ∀ k < n x, P x k) := by
  have rel : PrimrecRel (fun k x => P x k) := (hp.comp (Primrec.snd.pair Primrec.fst)).primrecRel
  exact (rel.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelUniformBinaryTemplate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A Turing-computable family of normalized, strictly saving templates

The returned arity and opcode list contain all control, parity masks and
signed dyadic coefficients. The selector has a single program for all
values of its input index. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

theorem midpoint_exponent (j : ℕ) :
    ((j+3 : ℕ) : ℝ) / (2*(j+2) : ℕ) = (1:ℝ)/2 + 1/(2*(j+2)) := by
  push_cast
  field_simp
  ring

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tape execution of the address-dependent coefficient lookup in a scale pass

A normalized template reads two adjacent bits of each slot per mathematical
column. The scanner remembers the first bit of each pair while traversing
the aligned slots. It then adds the column test to a finite vector over ℤ/2.
All physical address words and the coefficient stream are generated in tape
order from their common width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleStream
open IntegerMultiplication IntegerMultiplication.Code

theorem bit_value (x : ZMod 2) : ((decide (x = 1)).toNat : ZMod 2) = x := by
  have h : x = 0 ∨ x = 1 := by fin_cases x <;> first | left; rfl | right; rfl
  rcases h with rfl | rfl <;> decide

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def digit (b : Bool) : Fin 2 := if b then 1 else 0

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural ordinal layout of a physical scale bank

Every row extends its active address by independent prefix and suffix
spectators. Its natural ordinal numbers the entire flat array, while the
bits of the active ordinal supply the paired columns of the transform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleLayout

open IntegerMultiplication KernelScaleStream

theorem index_decomposition (n b m : ℕ) :
    (n / b / m)*(m*b) + (n / b % m)*b + n%b = n := by
  calc
    _ = (m*(n / b / m)+n/b%m)*b+n%b := by ring
    _ = n := by rw [Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]

end KernelScaleLayout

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

/-- The binary digits of a local address, in increasing place value. -/
noncomputable def bits (x : Fin 4) : Fin 2 → ZMod 2 := finFunctionFinEquiv.symm x

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshKernelAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

open IntegerMultiplication KernelScaleStream KernelScaleLayout

/-- The physical bit position of a kernel lane, column and pair bit. -/
noncomputable def slots (a h : ℕ) : (Fin (a+1) × (Fin h × Fin 2)) ≃ Fin ((a+1)*(2*h)) :=
  ((Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.trans (finCongr (Nat.mul_comm h 2)))).trans
    finProdFinEquiv).trans Fin.revPerm

theorem pairBound {h : ℕ} (t : Fin h) (b : Fin 2) : 2*t.val+b.val < 2*h := by omega

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshChildKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed selected addresses of a recursive Walsh child

A child transforms the two bits of its chosen lane in each column. All
other lanes are spectator coordinates shared by the input and output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open Finset Matrix KernelPass KernelScaleLayout

noncomputable def laneSlots (a h : ℕ) (j : Fin (a+1)) : Fin h × Fin 2 ↪ Fin ((a+1)*(2*h)) where
  toFun v := slots a h (j,v)
  inj' _ _ e := congrArg Prod.snd ((slots a h).injective e)

/-- The `2*h` bit positions of one child lane in its packed bank. -/
noncomputable def laneBits (a h : ℕ) (j : Fin (a+1)) : Finset (Fin ((a+1)*(2*h))) :=
  univ.map (laneSlots a h j)

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshWindowMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh matrix on a contiguous address window

Selecting the bits from `d` through `d+L-1` leaves the high quotient and
the low remainder fixed. On each such fiber the matrix entry is the
ordinary Walsh entry on the intervening `L` bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshWindow

open Finset

/-- Place an address bit in a contiguous window starting at offset `d`. -/
noncomputable def embed (n L d : ℕ) (h : d + L ≤ n) : Fin L ↪ Fin n where
  toFun j := ⟨j.val + d, by omega⟩
  inj' := by
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)

/-- The selected physical address bits of the window. -/
noncomputable def bits (n L d : ℕ) (h : d + L ≤ n) : Finset (Fin n) :=
  univ.image (embed n L d h)

/-- A window retains exactly the selected address bits. -/
noncomputable def middle {n : ℕ} (L d : ℕ) (x : Fin (2^n)) : Fin (2^L) :=
  ⟨x.val / 2^d % 2^L, Nat.mod_lt _ (by positivity)⟩

end FlatWalshWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshWindowRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinal rows of an embedded binary Walsh window -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshWindow

open Matrix

/-- Reassemble an active window from two spectator fields and its data bits. -/
noncomputable def pack (P L d n : ℕ) (width : P+L+d=n) :
    (Fin (2^P) × Fin (2^d)) × Fin (2^L) ≃ Fin (2^n) :=
  ((((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))).trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans finProdFinEquiv).trans
    (finCongr (by simp only [←width, pow_add] <;> ring))

end FlatWalshWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable working-range threshold for a recursive Walsh template

The input is a natural upper bound on the template's one-level growth factor.
Above the threshold every level reached at address width `k` has enough
rounding precision and the fanout padding exponent fits in half of `k`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

/-- A width threshold obtained directly from a template's one-level bound. -/
noncomputable def precisionCutoff (M : ℕ) : ℕ := 2^(4*(M+1))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_WalshPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectator rows for the selected-bit Walsh transform

Pad the spectator field once to a multiple of `W ^ J`. Every child then gets a whole
number of rows, while each original row still contains all `2 ^ s` selected addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace WalshPadding

open Filter

/-- For `s ≥ 2`, the largest piece uses `2 * A ^ (depth A s)` selected bits. -/
noncomputable def depth (A s : ℕ) : ℕ := Nat.log A (s / 2)

/-- Pad a row count up to a multiple of the combined fanout of all levels. -/
noncomputable def paddedRows (q W J : ℕ) : ℕ := W ^ J * (q ⌈/⌉ W ^ J)

theorem rows_le_paddedRows {q W J : ℕ} (hW : 0 < W) : q ≤ paddedRows q W J :=
  (ceilDiv_le_iff_le_mul (Nat.pow_pos hW)).mp le_rfl

end WalshPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable {I : Type} {r : Regime I} {k s : I → ℕ}

theorem total_figure (hk : Realizes r k) : Figure r (fun i => 2^(k i)) :=
  (Figure.natural 2).repeated hk

theorem rows_figure (hk : Realizes r k) (hs : Realizes r s) :
    Figure r (fun i => 2^(k i - s i)) := (Figure.natural 2).repeated (hk.minused hs)

theorem rowSize_figure (hs : Realizes r s) : Figure r (fun i => 2^(s i)) := total_figure hs

/-- Number of full-width record slots appended by the root padding stage. -/
noncomputable def extra (A W k s : ℕ) : ℕ :=
  (WalshPadding.paddedRows (2^(k-s)) W (WalshPadding.depth A s) - 2^(k-s))*2^s

end PhysicalWalsh.PaddingHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_WalshPieces
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partition into recursive Walsh pieces

The digit at position `j` counts the pieces of length `2 * A ^ j`.
One trailing bit uses the direct butterfly when the number of selected bits is odd.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Finset

/-- The multiplicities of the even Walsh pieces in increasing order of length. -/
noncomputable def walshPieceDigits (A s : ℕ) : List ℕ := A.digits (s / 2)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCharges
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer clocks and arena sizes for the recursive Walsh program

A body calls each child with an integral clock and stack allowance. Rounding the
local real upper bound down preserves every integral instruction count, so the
analytic recurrence applies without a new rounding charge at each child.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

/-- Time taken by a single level of the selected Walsh recurrence. -/
noncomputable def localTime (A : ℕ) (ρ c L P : ℝ) (j : ℕ) (V : ℝ) : ℝ :=
  c * L * V * (1 + ((2 : ℝ) * (A : ℝ)^j)^ρ) + P

open IntegerMultiplication Code

end PhysicalWalsh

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

/-- The fixed descriptor polynomial including any additive router setup. -/
noncomputable def envelopeSetup (K d : ℕ) (P : ℕ → ℝ) (w : ℕ) : ℝ :=
  K*((24*((w:ℝ)+1)+10)^d+1)+P w+1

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

/-- Base-`A` digit giving the number of pieces at level `j`. -/
noncomputable def digit (A s j : ℕ) := (s/2 / A^j) % A

/-- Number of selected bits before repetition `t` of digit `j`. -/
noncomputable def offset (A s j t : ℕ) := 2*((s/2) % A^j) + t*(2*A^j)

@[simp] theorem offset_first (A s : ℕ) : offset A s 0 0 = 0 := by simp [offset, Nat.mod_one]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

open IntegerMultiplication Code

variable {I H D : Type} [Codec H] [Codec D]

noncomputable def prepare (p : (H × List H) × D) := ((p.1.1,p.2),p.1.2)
noncomputable def finish (p : (H × D) × List H) := (p.2,p.1.2)

open GeneratorSyntax

end PhysicalWalsh.Sequence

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

open IntegerMultiplication Code PhysicalWalshNode KernelPass

variable {a W : ℕ}
  (hw : 0 < W)

noncomputable abbrev extent (A W k s : ℕ) := WalshPadding.paddedRows (2^(k-s)) W (WalshPadding.depth A s)*2^s

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBoundary
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical selected-Walsh pass through both padding boundaries

The original descriptor is retained during zero extension. The saved length
survives the variable-time recursive sweep, and the final prefix extraction
restores the compact two-counter header used by the terminal parity branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code

variable {I : Type}

/-- The infinite ordinal presentation of a zero-padded finite record stream. -/
noncomputable def zeroAfter {Y : Type*} [Zero Y] (n : ℕ) (x : ℕ → Y) (j : ℕ) := if j < n then x j else 0

theorem map_range {Y : Type*} (n : ℕ) (x : ℕ → Y) :
    (List.range n).map x = List.ofFn (fun j : Fin n => x j) := by
  apply List.ext_getElem
  · simp
  · intro j _ _; simp

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal coordinates of the physical odd Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication
variable {k : ℕ}

theorem span (hk : 1 ≤ k) : 2^(k-1)*2 = 2^k := by
  rw [← pow_succ, show k-1+1=k by omega]

/-- Adjacent tape words form a false/true pair in increasing ordinal order. -/
noncomputable def pack (hk : 1 ≤ k) : Fin (2^(k-1)) × Bool ≃ Fin (2^k) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (span hk))

theorem pack_val (hk : 1 ≤ k) (j : Fin (2^(k-1))) (b : Bool) :
    (pack hk (j,b)).val = 2*j.val + (if b then 1 else 0) := by
  change (finTwoEquiv.symm b).val + 2*j.val = _
  cases b <;> simp [finTwoEquiv, Nat.add_comm]

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional normalized butterfly on the terminal selected bit

After truncating the padded spectator rows, the last selected bit is the
low bit of the ordered record stream. The controller reads the parity of
the selected width from its unary tally and forwards the precision ruler to
the normalized butterfly precisely on the odd branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication Code Matrix

noncomputable def volume (k : ℕ) := 2^k*(k+1)
end PhysicalWalsh.Odd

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

open Filter ProductRecovery KernelPass.ComputableSyntax

/-- Convert an address-width cutoff into the unary input-length test, also
covering a fixed directory-validity threshold and the minimum working width. -/
noncomputable def widthGuard (base k : ℕ) : ℕ := base + 2^(2*(1024+k)) + 2

theorem widthGuard_ge (base k : ℕ) : 2 ≤ widthGuard base k ∧ base ≤ widthGuard base k := by
  exact ⟨Nat.le_add_left 2 _,(Nat.le_add_right base _).trans (Nat.le_add_right _ 2)⟩

end FixedCandidate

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

variable {A B Q I J : Type}

structure Track (A B : Type) where
  read : B → A
  write : B → A → B

noncomputable def symbols (p : Track A B) (m : Rule A Q I) : Rule B Q I := fun q seen =>
  (m q (p.read ∘ seen)).map fun a =>
    (a.1, fun j => (p.write (seen j) (a.2 j).1, (a.2 j).2))

end StagingBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- The staging alphabet exposes three immutable markers and a local write
that restores the empty symbol while preserving those markers. -/
structure Marks (B : Type) where
  left : B → Bool
  right : B → Bool
  origin : B → Bool
  clear : B → B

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

open IntegerMultiplication TM

variable {X J I : Type}

noncomputable abbrev Bank (J I : Type) := J ⊕ Option I

end StagingPorts

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLowerProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generation of the routed single-bit Walsh instruction stream

The generator expands each local instruction on its encoded unary fields and
replaces each internal-bit Walsh by a three-instruction routed call. The
resulting program includes both directions of each permutation and each
phase instruction needed for the adjoint transform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication IntegerMultiplication.Code

theorem flatMap_length_le {A B : Type*} (f : A → List B) (c : ℕ)
    (hf : ∀ x, (f x).length ≤ c) (l : List A) : (l.flatMap f).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := hf x
    omega

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the fifteen borrowed-fiber batches for every axis of a block

An instruction records its axis, batch and underlying fixed-bit circuit opcode.
The order of the generated instructions is the matrix multiplication order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code AxisWord

theorem flatMap_bound {A B : Type*} (w : List A) (f : A → List B) (C : ℕ)
    (hf : ∀ i ∈ w, (f i).length ≤ C) : (w.flatMap f).length ≤ w.length * C := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add
      (hf x List.mem_cons_self) (ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)))

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseStream
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prefix streams for tensor-product phase tables

At each pass the outer loop reads prefixes and the inner loop scans a local
coefficient table. These definitions keep the emitted records in tape order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream

variable {α β : Type*}

/-- One left-to-right scan of the table for each previous prefix. -/
noncomputable def extend (step : β → α → β) (prefixes : List β) (table : List α) : List β :=
  prefixes.flatMap fun p => table.map (step p)

@[simp] theorem length_extend (step : β → α → β) (prefixes : List β) (table : List α) :
    (extend step prefixes table).length = prefixes.length * table.length := by
  induction prefixes with
  | nil => simp [extend]
  | cons p ps ih =>
    simp [extend, Nat.succ_mul, Nat.add_comm] at ih ⊢

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordAdjoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boolean-controlled conjugation of a fixed-point phase record

P192 uses the odd modulus `2^(w+1)-1` for each component. The signed lift
is symmetric, including the two extreme representable values. Consequently
conjugation can keep the existing width and introduces no rounding error.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Star Strip
open ComplexConjugate

noncomputable def adjointValue (b : Bool) (z : ℂ) : ℂ := bif b then conj z else z

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients actually addressed by the expanded short-axis word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication Matrix
open scoped Matrix
noncomputable section
variable {a k : ℕ} [NeZero a]

noncomputable def phaseTags : List ℕ := [1,4,5,6,7,8,9,11,12,13,15,16,17]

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

open IntegerMultiplication Code Strip Staff Carry Grid ShortFourier AxisWord

/-- The coordinate and opcode fields consumed by the coefficient generator. -/
structure SlotQuery where
  axis : ℕ
  width : ℕ
  bits : ℕ
  tag : ℕ
  arg : ℕ
  half : Bool
  adj : Bool
  rank : Fin (2^width)
  axis_pos : 0 < axis

noncomputable instance instNeZeroNatAxis (q : SlotQuery) : NeZero q.axis := ⟨q.axis_pos.ne'⟩

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Opcode classification through both short-axis lowering passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord
open IntegerMultiplication.Code

/-- The first expansion still permits the Walsh on an internal bit. -/
noncomputable abbrev LoweredTag (t : ℕ) := t ∈ phaseTags ∨ t = 0 ∨ t = 10 ∨ t = 14

/-- The final expansion routes every Walsh to the half selector. -/
noncomputable abbrev FixedTag (t : ℕ) := t ∈ phaseTags ∨ t = 0 ∨ t = 10 ∨ t = 18

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchWordSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier action of the batched physical block word

A descriptor selects an axis, one of its fifteen batches of spectator fibers,
and an instruction from the restored fixed-bit circuit. Each instruction acts
on all its placed fibers at once and fixes every cell outside that placement.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix SynchronizedPadding SynchronizedBorrowing IntegerMultiplication.Code AxisWord

noncomputable section

variable {m : ℕ}
  (a c k : Fin m → ℕ)
  [∀ i, NeZero (a i)]
  (har : ∀ i, a i ≤ 2 ^ k i)
  (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)

theorem map_submatrix_prod {X Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (e : Z ≃ Y) (op : X → Matrix Y Y ℂ) (w : List X) :
    ((w.map fun x => (op x).submatrix e e).prod) = ((w.map op).prod).submatrix e e := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih, submatrix_mul_equiv]

theorem map_flatMap_prod {X Y M : Type} [Monoid M] (f : X → List Y) (g : Y → M) (w : List X) :
    ((w.flatMap f).map g).prod = (w.map fun x => ((f x).map g).prod).prod := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih]

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlacedSlot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase queries in a borrowing batch on a padded physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Code.Task Strip Staff Carry Grid ShortFourier AxisWord SynchronizedBorrowing

/-- The low-order half-rank supplied by a successful inverse placement.
Unused or padded cells use a unit phase. -/
noncomputable def SlotQuery.atFlat (q : SlotQuery) (flat : ℕ) : SlotQuery :=
  { q with
    half := decide (2^q.width < flat+1)
    rank := ⟨flat % 2^q.width,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ }

end PhaseTable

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

open Matrix IntegerMultiplication.Code AxisWord SynchronizedBorrowing PhaseTable

noncomputable section

/-- Index in the three-table Walsh factorization. -/
noncomputable def phaseRound (micro : ℕ) : Fin 3 := if micro = 3 then 0 else if micro = 5 then 1 else 2

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMixedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time, visited cells and accuracy of a guarded phase application pass

The coefficient stream is supplied in lexicographic order on the wider guard
grid. The data need no conversion to that width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FixedPoint

open IntegerMultiplication Code

variable {I : Type} (k : I → ℕ)

noncomputable abbrev PhaseAddress (i : I) := Fin (2 ^ k i)

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical time and space for the complete sweep of even Walsh pieces

The record-width and selector bounds hold at each invocation. The machine
constant covers every exceptional finite width, and charges the final copy to
the physical output tape as part of the same asymptotic cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code PhysicalWalshNode KernelPass Filter

noncomputable def sparseTime (ρ : ℝ) (k : ℕ) :=
  ⌈(2:ℝ)^k*k*(1+(k:ℝ))^ρ*(1+Real.log (2+(k:ℝ)))⌉₊

noncomputable def sparseSpace (k : ℕ) := 2^k*k

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact semantics of the full finite-tape box program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedPadding

noncomputable section

variable {k : ℕ}
  {b : List (ℕ × ℕ)}

theorem reverse_rows {X A : Type} [Fintype A] [DecidableEq A]
    (f : X → Matrix A A ℂ) (w : List X) :
    (w.reverse.map (fun x => (f x)ᴴ)).prod = (w.map f).prodᴴ := by
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, conjTranspose_mul, ih]

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-candidate transform program from physical opcode semantics

The physical branch at a ticket updates the array in packed address order.
The program translates the incoming and outgoing records through the fixed
directory equivalence. Its exact isometry at tick `t` is the matrix of ticket
`length - 1 - t` in the generated directed word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedPoint FixedCandidate Matrix WithLp
  ShortFourier ShortFourier.BatchWord ProductMatrixLayers
  SynchronizedPadding ProductRecovery

noncomputable section

noncomputable def ticketIndex {m : ℕ} (t : ℕ) (ht : t < m) : Fin m := ⟨m - 1 - t, by omega⟩

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleArithmeticClocks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calibration of arithmetic files before choosing a physical digit split -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open Filter GeneratorSyntax

/-- For each reciprocal target exponent, one fixed calibration has both a fast
clock and linear storage. The index and resource constants are proof witnesses. -/
noncomputable def Calibrated (T S : ℕ → ℕ → ℕ) : Prop :=
  ∀ j : ℕ, ∃ i : ℕ, ∃ H : ℝ, ∃ D : ℕ, 0 ≤ H ∧
    (∀ᶠ n : ℕ in atTop, (T i n : ℝ) ≤ H*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))) ∧
    ∀ᶠ n : ℕ in atTop, S i n ≤ D*(n+1)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateTupleCalibration
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calibration witnesses for a computable enumeration of physical candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open Filter FixedLayer

/-- Every code parameter can be included in the enumeration, even for tuple
types with dependent numerical encodings. Illegal encodings use a fixed default. -/
noncomputable def decodeParameter (P : Type) [Primcodable P] [Inhabited P] (n : ℕ) : P :=
  (Encodable.decode n).getD default

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeGram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational address coordinates for the label routing

Two constant coordinates and one coordinate for each outer position and inner
word suffice to realize the Gram blocks used by the interchange. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

noncomputable abbrev GramIndex (h : ℕ) (U : Type*) := Bool ⊕ (Fin h × U)

/-- The ambient space has dimension independent of the number of outer labels. -/
theorem card_gramIndex (h : ℕ) (U : Type*) [Fintype U] :
    Fintype.card (GramIndex h U) = 2 + h * Fintype.card U := by simp [GramIndex]

noncomputable def orientation : Bool → ℚ
  | false => 1
  | true => -1

variable {h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]

/-- A rational coordinate form. The two special basis vectors are orthonormal;
distinct outer positions are mutually orthogonal. -/
noncomputable def gramCoefficients (weights : U → U → ℚ) (p : ℕ) :
    Matrix (GramIndex h U) (GramIndex h U) ℚ
  | .inl b, .inl c => if b = c then 1 else 0
  | .inr (i,u), .inr (j,v) => if i = j then -weights u v / p else 0
  | _, _ => 0

/-- The two vectors at a label share the inner-word coordinates with opposite signs. -/
noncomputable def gramVector (b : Bool) (v : Fin h → U) : GramIndex h U → ℚ :=
  Pi.single (.inl b) 1 +
    orientation b • ∑ i : Fin h, Pi.single (.inr (i, v i)) 1

theorem gramVector_pairing (weights : U → U → ℚ) (p : ℕ)
    (v w : Fin h → U) (b c : Bool) :
    (gramCoefficients weights p).toBilin' (gramVector b v) (gramVector c w) =
      if b = c then 1 - (∑ i, weights (v i) (w i)) / p
      else (∑ i, weights (v i) (w i)) / p := by
  classical
  simp only [gramVector, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    map_sum, LinearMap.sum_apply, Matrix.toBilin'_single]
  simp [gramCoefficients, div_eq_mul_inv, Finset.sum_neg_distrib]
  cases b <;> cases c <;> simp [orientation, sub_eq_add_neg, ← Finset.sum_mul]

/-- Insert the two main coordinates, switching their order on destination endpoints. -/
noncomputable def gramEmbed (side : Bool) (v : Fin h → U) :
    (Bool → ℚ) →ₗ[ℚ] (GramIndex h U → ℚ) :=
  Fintype.linearCombination ℚ fun b => gramVector (side.xor b) v

/-- Read the coordinates by pairing against the oriented vectors at this endpoint. -/
noncomputable def gramRead (weights : U → U → ℚ) (p : ℕ) (side : Bool) (v : Fin h → U) :
    (GramIndex h U → ℚ) →ₗ[ℚ] (Bool → ℚ) :=
  LinearMap.pi fun b => (gramCoefficients weights p).toBilin' (gramVector (side.xor b) v)

/-- Within a side the count is zero and across sides it is exactly `p`. The
orientation reversal consequently gives identity transfers between *all*
pairs of endpoints in a rectangle. -/
theorem gramRead_comp_embed (weights : U → U → ℚ) {p : ℕ} (hp : 0 < p)
    (s t : Bool) (v w : Fin h → U)
    (hc : (∑ i, weights (v i) (w i)) = if s = t then 0 else (p : ℚ)) :
    (gramRead weights p s v).comp (gramEmbed t w) = LinearMap.id := by
  have hpair (b c : Bool) :
      (gramCoefficients weights p).toBilin' (gramVector (s.xor b) v) (gramVector (t.xor c) w)
        = if b = c then 1 else 0 := by
    rw [gramVector_pairing, hc]
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    cases s <;> cases t <;> cases b <;> cases c <;> simp [hp']
  apply LinearMap.ext
  intro x
  funext b
  simp only [LinearMap.comp_apply, gramRead, LinearMap.pi_apply, gramEmbed,
    Fintype.linearCombination_apply, map_sum, map_smul, hpair, LinearMap.id_apply]
  simp [mul_ite]

/-- The Boolean far relation in the rectangle partition supplies the Gram
hypothesis directly as a count of outer coordinates. -/
theorem gramRead_comp_embed_farCount (far : U → U → Prop) [DecidableRel far]
    {p : ℕ} (hp : 0 < p) (s t : Bool) (v w : Fin h → U)
    (hc : (Finset.univ.filter fun i => far (v i) (w i)).card =
      if s = t then 0 else p) :
    (gramRead (fun u u' => if far u u' then 1 else 0) p s v).comp (gramEmbed t w) =
      LinearMap.id := by
  apply gramRead_comp_embed _ hp
  simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    using congrArg (fun n : ℕ => (n : ℚ)) hc

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeLabels
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The inner low-rank Hamming matrix for address interchange

On words of length `2 * p - 1`, a Hamming distance divisible by the prime `p`
is either zero or `p`. Expanding the finite-field indicator gives a factorization
through one constant feature and tuples of `p - 1` positions and their letters.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

noncomputable abbrev Word (p q : ℕ) := Fin (2 * p - 1) → Fin q

/-- The indicator for equality or distance `p` between two inner labels. -/
noncomputable def innerMatrix (p q : ℕ) : Matrix (Word p q) (Word p q) (ZMod p) :=
  fun x y => if x = y ∨ hammingDist x y = p then 1 else 0

/-- The field polynomial detecting distance zero and distance `p`. -/
theorem equalOrFar_polynomial {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (x y : Fin (2 * p - 1) → α) :
    (if x = y ∨ hammingDist x y = p then 1 else 0 : ZMod p) =
      1 - (hammingDist x y : ZMod p) ^ (p - 1) := by
  have hlt : hammingDist x y < 2 * p := by
    have hp := (Fact.out : p.Prime).pos
    have := hammingDist_le_card_fintype (x := x) (y := y)
    simpa using this.trans_lt (by simpa using (show 2 * p - 1 < 2 * p by omega))
  have hd : p ∣ hammingDist x y ↔ x = y ∨ hammingDist x y = p := by
    constructor
    · rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · left
        exact hammingDist_eq_zero.mp (by simpa using hk)
      · right
        simpa using hk
      · have hk' : 2 * p ≤ hammingDist x y := by
          rw [hk, Nat.mul_comm 2 p]
          exact Nat.mul_le_mul_left p (by omega)
        omega
    · rintro (rfl | h)
      · simp
      · simp [h]
  rw [ZMod.pow_card_sub_one]
  by_cases h : x = y ∨ hammingDist x y = p
  · have hz := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (hd.mpr h)
    simp [h, hz]
  · have hz : (hammingDist x y : ZMod p) ≠ 0 :=
      fun hc => h (hd.mp ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hc))
    simp [h, hz]

theorem innerMatrix_apply (p q : ℕ) [Fact p.Prime] (x y : Word p q) :
    innerMatrix p q x y = 1 - (hammingDist x y : ZMod p) ^ (p - 1) :=
  equalOrFar_polynomial p x y

noncomputable abbrev Positions (p : ℕ) := Fin (p - 1) → Fin (2 * p - 1)
noncomputable abbrev Letters (p q : ℕ) := Fin (p - 1) → Fin q

/-- An ordered monomial together with the values of the row word at its positions. -/
noncomputable abbrev InnerFeature (p q : ℕ) := Unit ⊕ (Positions p × Letters p q)

noncomputable def innerLeft (p q : ℕ) : Matrix (Word p q) (InnerFeature p q) (ZMod p)
  | _, .inl _ => 1
  | x, .inr (positions, letters) => if letters = x ∘ positions then 1 else 0

noncomputable def innerRight (p q : ℕ) : Matrix (InnerFeature p q) (Word p q) (ZMod p)
  | .inl _, _ => 1
  | .inr (positions, letters), y =>
    -(∏ i, if letters i ≠ y (positions i) then 1 else 0)

theorem cast_hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α] (p : ℕ)
    (x y : ι → α) :
    (hammingDist x y : ZMod p) = ∑ i, if x i ≠ y i then 1 else 0 := by
  simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

/-- Explicit factorization of the equal-or-far matrix over the data field. -/
theorem innerMatrix_factor (p q : ℕ) [Fact p.Prime] :
    innerMatrix p q = innerLeft p q * innerRight p q := by
  ext x y
  rw [innerMatrix_apply, cast_hammingDist, Fintype.sum_pow, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [innerLeft, innerRight, ite_mul, Function.comp_def, sub_eq_add_neg]

theorem card_innerFeature (p q : ℕ) :
    Fintype.card (InnerFeature p q) = 1 + (2 * p - 1) ^ (p - 1) * q ^ (p - 1) := by
  simp [InnerFeature, Positions, Letters]

/-- An outer label consists of a word of inner labels. -/
noncomputable abbrev Label (p q : ℕ) := Fin (2 * p - 1) → Word p q

/-- Each off-diagonal pair differs in exactly `p` outer positions. In each
differing position the inner words have Hamming distance exactly `p`. -/
noncomputable def hammingLabelMatrix (p q : ℕ) : Matrix (Label p q) (Label p q) (ZMod p) :=
  fun v w => if v = w ∨
    (hammingDist v w = p ∧ ∀ i, v i ≠ w i → hammingDist (v i) (w i) = p) then 1 else 0

/-- Entrywise polynomial used for the two-level factorization. -/
theorem hammingLabelMatrix_apply (p q : ℕ) [Fact p.Prime] (v w : Label p q) :
    hammingLabelMatrix p q v w =
      (1 - (hammingDist v w : ZMod p) ^ (p - 1)) * ∏ i, innerMatrix p q (v i) (w i) := by
  classical
  rw [← equalOrFar_polynomial p v w]
  by_cases h : ∀ i, v i = w i ∨ hammingDist (v i) (w i) = p
  · have h' : ∀ i, v i ≠ w i → hammingDist (v i) (w i) = p :=
      fun i hi => (h i).resolve_left hi
    unfold hammingLabelMatrix
    rw [if_congr (or_congr_right (and_iff_left h')) rfl rfl]
    simp [innerMatrix, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hvw : v ≠ w := fun heq => hi (.inl (congrFun heq i))
    have h' : ¬ (∀ i, v i ≠ w i → hammingDist (v i) (w i) = p) :=
      fun heq => hi (.inr (heq i (fun hEq => hi (.inl hEq))))
    have hz : ∏ j, innerMatrix p q (v j) (w j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [innerMatrix, hi])
    simp [hammingLabelMatrix, hvw, h', hz]

end Interchange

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

/-- Skeleton factorization using exactly as many original rows and columns as
the rank. The selected minor is nonsingular, including the empty minor when
the rank is zero. -/
theorem exists_skeleton (A : Matrix L L K) :
    ∃ I J : Fin A.rank → L, Function.Injective I ∧ Function.Injective J ∧
      IsUnit (A.submatrix I J) ∧
      A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id = A := by
  classical
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  rw [← A.rank_eq_finrank_span_cols] at h
  obtain ⟨f, hf, hspan, hind⟩ := h
  choose J hJ using hf
  let C := A.submatrix id J
  have hc : C.col = f := funext hJ
  have hCJ : Function.Injective J := by
    intro i j hij
    exact hind.injective ((hJ i).symm.trans ((congrArg A.col hij).trans (hJ j)))
  have hD (j : L) : ∃ c : Fin A.rank → K, ∑ t, c t • C.col t = A.col j := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hc, hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose d hd using hD
  let D : Matrix (Fin A.rank) L K := Matrix.of fun i j => d j i
  have hCD : C * D = A := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.col, D, Finset.sum_apply, mul_comm] using
      congrFun (hd j) i
  have hCrank : C.rank = A.rank := by
    rw [C.rank_eq_finrank_span_cols, hc, hspan, ← A.rank_eq_finrank_span_cols]
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range C.row)
  rw [← C.rank_eq_finrank_span_row, hCrank] at h
  obtain ⟨g, hg, _, hgi⟩ := h
  choose I hI using hg
  let M := A.submatrix I J
  have hm : M.row = g := funext hI
  have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp (hm ▸ hgi)
  refine ⟨I, J, ?_, hCJ, hu, ?_⟩
  · intro i j hij
    exact hgi.injective ((hI i).symm.trans ((congrArg C.row hij).trans (hI j)))
  · have hselected : M * D = A.submatrix I id := by
      ext i j
      exact congrFun (congrFun hCD (I i)) j
    change C * M⁻¹ * A.submatrix I id = A
    rw [← hselected, Matrix.mul_assoc, M.nonsing_inv_mul_cancel_left D
      (M.isUnit_iff_isUnit_det.mp hu), hCD]


variable {B E : Type*} [Fintype B] [AddCommGroup E] [Module K E]
variable [DecidableEq L]

/-- Matrix application to any data module, such as a row of extension-field symbols. -/
noncomputable def applyRows {I J : Type*} [Fintype J] (M : Matrix I J K) (x : J → E) (i : I) : E :=
  ∑ j, M i j • x j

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

noncomputable def Edges (p : ℕ) (x y : Label p (2 ^ k)) : Prop :=
  hammingDist x y = p ∧ ∀ i, x i ≠ y i → hammingDist (x i) (y i) = p

theorem edges_symm {x y : Label p (2 ^ k)} (h : Edges p x y) : Edges p y x := by
  refine ⟨(hammingDist_comm _ _).trans h.1, fun i hi => ?_⟩
  exact (hammingDist_comm _ _).trans (h.2 i hi.symm)

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOuter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of the outer label matrix

In each monomial of the outer Hamming-distance polynomial, the coordinates used
by the monomial retain their row indices. Every other coordinate uses the inner
matrix factorization. This gives a factorization of each monomial even when
coordinates occur repeatedly in it. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open scoped BigOperators

noncomputable abbrev PatchFeature (U S : Type*) {h : ℕ} (d : Finset (Fin h)) :=
  (d → U) × ({i : Fin h // i ∉ d} → S)

theorem patch_factor {U S F : Type*} [Field F] [Fintype S] [Fintype U]
    [DecidableEq U] {h : ℕ} (d : Finset (Fin h))
    (A : Matrix U S F) (B : Matrix S U F)
    (g : (d → U) → (Fin h → U) → F) :
    ∃ (L : Matrix (Fin h → U) (PatchFeature U S d) F)
      (R : Matrix (PatchFeature U S d) (Fin h → U) F),
      ∀ v w, (L * R) v w =
        g (fun i => v i) w * ∏ i, (A * B) (v i) (w i) := by
  classical
  let l : Matrix (Fin h → U) (PatchFeature U S d) F := fun v z =>
    if z.1 = (fun i : d => v i) then ∏ i : {i : Fin h // i ∉ d}, A (v i) (z.2 i) else 0
  let r : Matrix (PatchFeature U S d) (Fin h → U) F := fun z w =>
    (g z.1 w * ∏ i : d, (A * B) (z.1 i) (w i)) *
      ∏ i : {i : Fin h // i ∉ d}, B (z.2 i) (w i)
  refine ⟨l, r, fun v w => ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [l, r, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  conv_lhs =>
    enter [2, z]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun (i : {i : Fin h // i ∉ d}) (j : S) => A (v i) j * B j (w i)), mul_assoc]
  congr 1
  rw [show Finset.Subtype.fintype d = Subtype.fintype (fun i => i ∈ d) from Subsingleton.elim _ _]
  exact Fintype.prod_subtype_mul_prod_subtype (· ∈ d) (fun i => (A * B) (v i) (w i))

theorem patch_card {U S : Type*} [Fintype U] [Fintype S]
    {h t : ℕ} (d : Finset (Fin h)) (hd : d.card ≤ t) (ht : t ≤ h)
    (hs : Fintype.card S ≤ Fintype.card U) :
    Fintype.card (PatchFeature U S d) ≤ Fintype.card S ^ (h-t) * Fintype.card U ^ t := by
  classical
  let c := Fintype.card S
  let n := Fintype.card U
  have hdiff : Fintype.card {i : Fin h // i ∉ d} = h - d.card := by
    simp [Fintype.card_subtype_compl]
  simp only [PatchFeature, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hdiff]
  change n ^ d.card * c ^ (h - d.card) ≤ c ^ (h-t) * n ^ t
  rw [show h - d.card = (h-t)+(t-d.card) by omega, pow_add]
  calc
    n ^ d.card * (c ^ (h-t) * c ^ (t-d.card)) ≤
        n ^ d.card * (c ^ (h-t) * n ^ (t-d.card)) := by gcongr
    _ = c ^ (h-t) * n ^ t := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hd]

/-- The outer kernel prior to specializing the field and the word alphabet. -/
noncomputable def outerLabelMatrix {U F : Type*} [Field F] [DecidableEq U]
    (K : Matrix U U F) (h t : ℕ) : Matrix (Fin h → U) (Fin h → U) F :=
  fun v w => (1 - (∑ i, if v i ≠ w i then (1 : F) else 0) ^ t) * ∏ i, K (v i) (w i)

noncomputable def patchSupport {h t : ℕ} : Option (Fin t → Fin h) → Finset (Fin h)
  | none => ∅
  | some u => Finset.univ.image u

noncomputable def patchWeight {U F : Type*} [Field F] [DecidableEq U] {h t : ℕ} :
    (a : Option (Fin t → Fin h)) → (patchSupport a → U) → (Fin h → U) → F
  | none, _, _ => 1
  | some u, z, w => -(∏ j : Fin t,
    if z ⟨u j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ ≠ w (u j) then 1 else 0)

/-- Tensor the inner factorization over all outer coordinates, suppressing its
rank saving only at the coordinates tested by a monomial. -/
theorem outerLabelMatrix_rank_le {U S F : Type*} [Field F] [Fintype S] [Fintype U]
    [DecidableEq U] (A : Matrix U S F) (B : Matrix S U F) {h t : ℕ} (ht : t ≤ h)
    (hs : Fintype.card S ≤ Fintype.card U) :
    (outerLabelMatrix (A * B) h t).rank ≤
      (1 + h^t) * (Fintype.card S ^ (h-t) * Fintype.card U ^ t) := by
  classical
  let Terms := Option (Fin t → Fin h)
  let Features (a : Terms) := PatchFeature U S (patchSupport a)
  have hf (a : Terms) := patch_factor (patchSupport a) A B (patchWeight a)
  choose L R hLR using hf
  let left : Matrix (Fin h → U) (Sigma Features) F := fun v z => L z.1 v z.2
  let right : Matrix (Sigma Features) (Fin h → U) F := fun z w => R z.1 z.2 w
  have heq : outerLabelMatrix (A * B) h t = left * right := by
    ext v w
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    change _ = ∑ a : Terms, (L a * R a) v w
    simp_rw [hLR]
    rw [← Finset.sum_mul, Fintype.sum_option]
    simp [outerLabelMatrix, patchWeight, Fintype.sum_pow, sub_eq_add_neg]
  rw [heq]
  apply ((Matrix.rank_mul_le_left left right).trans left.rank_le_card_width).trans
  rw [Fintype.card_sigma]
  have hcard (a : Terms) : Fintype.card (Features a) ≤
      Fintype.card S ^ (h-t) * Fintype.card U ^ t := by
    apply patch_card _ _ ht hs
    cases a with
    | none => simp [patchSupport]
    | some u => simpa [patchSupport] using (Finset.card_image_le (s := Finset.univ) (f := u))
  calc
    _ ≤ ∑ _a : Terms, Fintype.card S ^ (h-t) * Fintype.card U ^ t :=
      Finset.sum_le_sum fun a _ => hcard a
    _ = _ := by simp [Terms, Nat.add_comm]

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOuterSize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates for the two-level equality-or-far label matrix

For a word of outer length `h = 2p − 1`, any term in the support polynomial
depends on at most `t = p − 1` outer coordinates. Bounding the feature count
on the other coordinates yields a saving of exactly `p²` powers of `q`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

theorem innerFeatureCount_le (h t q : ℕ) (hq : 0 < q) :
    1 + (h * q) ^ t ≤ (1 + h ^ t) * q ^ t := by
  rw [mul_pow, add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.one_le_pow _ _ hq) _

/-- Explicit form of the `O_p(q^(-p²))` relative rank bound, with both
label counts kept integral and a constant depending only on `p`. -/
theorem outerLabelRankSavings {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let h := 2 * p - 1
    let t := p - 1
    let r := 1 + (h * q) ^ t
    let n := q ^ h
    (1 + h ^ t) * r ^ (h - t) * n ^ t * q ^ (p ^ 2) ≤
      (1 + h ^ t) ^ (1 + (h - t)) * n ^ h := by
  dsimp only
  let h := 2 * p - 1
  let t := p - 1
  change (1 + h ^ t) * (1 + (h * q) ^ t) ^ (h - t) * (q ^ h) ^ t * q ^ (p ^ 2)
    ≤ (1 + h ^ t) ^ (1 + (h - t)) * (q ^ h) ^ h
  have h₁ : h - t = p := by dsimp [h, t]; omega
  have h₂ : h = t + p := by dsimp [h, t]; omega
  have h₃ : t * (h - t) + h * t + p ^ 2 = h * h := by
    rw [h₁, h₂]
    ring
  calc
    _ ≤ (1 + h ^ t) * ((1 + h ^ t) * q ^ t) ^ (h - t) * (q ^ h) ^ t * q ^ (p ^ 2) := by
      gcongr
      exact innerFeatureCount_le h t q hq
    _ = _ := by
      rw [mul_pow, pow_add, pow_one, ← pow_mul, ← pow_mul, ← pow_mul]
      calc
        _ = ((1 + h ^ t) * (1 + h ^ t) ^ (h - t)) *
            (q ^ (t * (h - t)) * q ^ (h * t) * q ^ (p ^ 2)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, h₃]

/-- For an alphabet of size at least the explicit `p`-dependent threshold,
the inner feature factor uses at most the number of inner words. -/
theorem innerLabelFeatureCount_le_wordCount {p q : ℕ} (hp : 0 < p)
    (hq : 1 + (2 * p - 1) ^ (p - 1) ≤ q) :
    1 + ((2 * p - 1) * q) ^ (p - 1) ≤ q ^ (2 * p - 1) := by
  let h := 2 * p - 1
  let t := p - 1
  change 1 + (h * q) ^ t ≤ q ^ h
  change 1 + h ^ t ≤ q at hq
  have hq' : 0 < q := by omega
  calc
    _ ≤ (1 + h ^ t) * q ^ t := innerFeatureCount_le h t q hq'
    _ ≤ q * q ^ t := Nat.mul_le_mul_right _ hq
    _ = q ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ q ^ h := Nat.pow_le_pow_right hq' (by dsimp [t, h]; omega)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank saving for the two-level interchange label matrix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

theorem card_word (p q : ℕ) : Fintype.card (Word p q) = q ^ (2*p-1) := by
  simp [Word]

theorem card_label (p q : ℕ) :
    Fintype.card (Label p q) = (q ^ (2*p-1)) ^ (2*p-1) := by
  simp [Label, Word]

theorem hammingLabelMatrix_eq_outer (p q : ℕ) [Fact p.Prime] :
    hammingLabelMatrix p q =
      outerLabelMatrix (innerLeft p q * innerRight p q) (2*p-1) (p-1) := by
  rw [← innerMatrix_factor]
  ext v w
  rw [hammingLabelMatrix_apply, cast_hammingDist]
  rfl

/-- The relative rank is at most a constant depending only on the characteristic
times `q^(-p²)`, for every positive alphabet size, including small alphabets. -/
theorem hammingLabelMatrix_rank_saving (p q : ℕ) [Fact p.Prime] (hq : 0 < q) :
    (hammingLabelMatrix p q).rank * q ^ (p^2) ≤
      (1 + (2*p-1)^(p-1))^(p^2) * Fintype.card (Label p q) := by
  let h := 2*p-1
  let t := p-1
  let c := 1 + h^t
  have hp := (Fact.out : p.Prime).two_le
  change _ ≤ c^(p^2) * _
  by_cases hlarge : c ≤ q
  · have hdim : Fintype.card (InnerFeature p q) ≤ Fintype.card (Word p q) := by
      rw [card_word, card_innerFeature, ← mul_pow]
      exact innerLabelFeatureCount_le_wordCount (by omega) hlarge
    have hr := outerLabelMatrix_rank_le (innerLeft p q) (innerRight p q)
      (h := h) (t := t) (by dsimp [h,t]; omega) hdim
    rw [← hammingLabelMatrix_eq_outer, card_innerFeature, ← mul_pow, card_word] at hr
    have he : 1 + (h-t) ≤ p^2 := by
      have hdiff : h-t = p := by dsimp [h,t]; omega
      rw [hdiff]
      nlinarith [show 0 ≤ (p-2) from Nat.zero_le _]
    calc
      _ ≤ (c * ((1 + (h*q)^t)^(h-t) * (q^h)^t)) * q^(p^2) :=
        Nat.mul_le_mul_right _ hr
      _ ≤ c^(1+(h-t)) * (q^h)^h := by
        rw [← mul_assoc c]
        exact outerLabelRankSavings (by omega : 0 < p) hq
      _ ≤ _ := by
        rw [card_label]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [c]; omega) he)
  · calc
      _ ≤ Fintype.card (Label p q) * q^(p^2) :=
        Nat.mul_le_mul_right _ (Matrix.rank_le_card_width _)
      _ ≤ Fintype.card (Label p q) * c^(p^2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := Nat.mul_comm ..

end Interchange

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

noncomputable def incidenceCoefficient (p : ℕ) : ℝ :=
  (((2*p-1).choose p : ℕ) : ℝ)^(p+1) * 2^(p^2)

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRecurrence
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Time per symbol of recursive field interchange

In a call on two width-`e` fields, a recursive field has width
`(e - 1) / (m + 2*a)`. The main calls carry at most `2*m^γ` units of
relative volume altogether, and the `2*a` reserve calls carry one unit each.
Strict slack in the resulting contraction absorbs the linear local work.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter

/-- Select an odd data characteristic making the cost exponent of the shared
swap computation smaller than any prescribed `γ > 1/2`. -/
theorem exists_interchange_characteristic {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧
      1 / 2 + (3 * (p : ℝ) - 1) / (p : ℝ) ^ 2 < γ := by
  obtain ⟨s : ℕ, hs⟩ := exists_nat_gt (3 / (γ - 1 / 2))
  obtain ⟨p, hps, hp⟩ := Nat.exists_infinite_primes (max 3 s)
  have hp3 : 3 ≤ p := (le_max_left ..).trans hps
  have hs' : (s : ℝ) ≤ p := by exact_mod_cast (le_max_right 3 s).trans hps
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hg : 0 < γ - 1 / 2 := sub_pos.mpr hγ
  have hrs := (div_lt_iff₀ hg).mp (lt_of_lt_of_le hs hs')
  refine ⟨p, hp, by omega, ?_⟩
  have hr : (3 * (p : ℝ) - 1) / (p : ℝ) ^ 2 < γ - 1 / 2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos hp')).mpr
    nlinarith [mul_lt_mul_of_pos_right hrs hp']
  linarith

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSwapSpectrum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous sum/difference coordinates for disjoint swaps

An address contains two ordered fields per query. At a two-element orbit of a
swap, store the sum at the smaller address and the oriented difference at the
larger. A fixed address stores its input. Both the forward and inverse steps
therefore read only the current row and one swapped copy of it.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SwapSpectrum

variable {J C K : Type*} [DecidableEq J] [CommRing K]

noncomputable abbrev Address (J C : Type*) := J → C × C
noncomputable abbrev Row (J C K : Type*) := Address J C → K

/-- Interchange the two fields indexed by `j`, preserving every other field. -/
noncomputable def swap (j : J) (x : Address J C) : Address J C :=
  Function.update x j (x j).swap

@[simp] theorem swap_self (j : J) (x : Address J C) : swap j x j = (x j).swap := by
  simp [swap]

theorem swap_other {i j : J} (h : i ≠ j) (x : Address J C) : swap j x i = x i := by
  simp [swap, h]

@[simp] theorem swap_twice (j : J) (x : Address J C) : swap j (swap j x) = x := by
  funext i
  by_cases h : i = j
  · subst i; simp
  · simp [swap_other h]

theorem swap_comm {i j : J} (h : i ≠ j) (x : Address J C) :
    swap i (swap j x) = swap j (swap i x) := by
  funext a
  by_cases hi : a = i
  · subst a; simp [swap_other h]
  by_cases hj : a = j
  · subst a; simp [swap_other h.symm]
  simp [swap_other hi, swap_other hj]

noncomputable def swapRow (j : J) (f : Row J C K) : Row J C K := fun x => f (swap j x)

/-- A pointwise linear combination of the ordinary row and its swapped copy. -/
noncomputable def pairStep (j : J) (coeff : C × C → K × K) : Row J C K →ₗ[K] Row J C K where
  toFun f x := (coeff (x j)).1 * f x + (coeff (x j)).2 * f (swap j x)
  map_add' _ _ := by ext; simp [mul_add] <;> ring
  map_smul' _ _ := by ext; simp <;> ring

variable [LinearOrder C]

noncomputable def forward (v : C × C) : K × K :=
  if v.1 = v.2 then (1, 0) else if v.1 < v.2 then (1, 1) else (-1, 1)

noncomputable def backward (half : K) (v : C × C) : K × K :=
  if v.1 = v.2 then (1, 0) else if v.1 < v.2 then (half, half) else (-half, half)

theorem two_steps (j : J) (half : K) (hh : 2 * half = 1) (f : Row J C K) :
    pairStep j (backward half) (pairStep j forward f) = f ∧
    pairStep j forward (pairStep j (backward half) f) = f := by
  constructor <;> funext x <;>
    obtain hl | h | hg := lt_trichotomy (x j).1 (x j).2 <;>
    simp [pairStep, forward, backward, *, ne_of_lt, ne_of_gt,
      not_lt_of_gt] <;>
    linear_combination (f x) * hh

/-- The one-query coordinate change and its exact inverse. -/
noncomputable def localEquiv (j : J) (half : K) (hh : 2 * half = 1) : Row J C K ≃ₗ[K] Row J C K where
  __ := pairStep j forward
  invFun := pairStep j (backward half)
  left_inv f := (two_steps j half hh f).1
  right_inv f := (two_steps j half hh f).2

/-- Sign of the spectral coordinate, including eigenvalue one at fixed points. -/
noncomputable def sign (j : J) (x : Address J C) : K := if (x j).2 < (x j).1 then -1 else 1

theorem local_diagonal (j : J) (half : K) (hh : 2 * half = 1) (f : Row J C K) :
    localEquiv j half hh (swapRow j f) = fun x => sign j x * localEquiv j half hh f x := by
  funext x
  change (pairStep j forward (swapRow j f)) x = sign j x * (pairStep j forward f) x
  by_cases he : (x j).1 = (x j).2
  · have hs : swap j x = x := by
      funext i
      by_cases hi : i = j
      · subst i; apply Prod.ext <;> simp [he]
      · exact swap_other hi x
    simp [pairStep, forward, sign, swapRow, he, hs]
  · rcases lt_or_gt_of_ne he with hl | hg <;>
      simp [pairStep, forward, sign, swapRow, *, not_lt_of_gt, ne_of_gt]
    ring

theorem local_comm_swap {i j : J} (h : i ≠ j) (half : K) (hh : 2 * half = 1)
    (f : Row J C K) :
    localEquiv i half hh (swapRow j f) = swapRow j (localEquiv i half hh f) := by
  funext x
  change (pairStep i forward (swapRow j f)) x = (pairStep i forward f) (swap j x)
  simp [pairStep, swapRow, swap_other h, swap_comm h]

theorem local_comm_sign {i j : J} (h : i ≠ j) (half : K) (hh : 2 * half = 1)
    (f : Row J C K) :
    localEquiv i half hh (fun x => sign j x * f x) = fun x => sign j x * localEquiv i half hh f x := by
  funext x
  change (pairStep i forward _) x = _ * (pairStep i forward f) x
  by_cases hsign : (x j).2 < (x j).1 <;> simp [pairStep, sign, swap_other h.symm, hsign]
  ring

/-- Transform each pair in sequence. Its inverse runs the inverse steps in reverse. -/
noncomputable def spectrum (js : List J) (half : K) (hh : 2 * half = 1) : Row J C K ≃ₗ[K] Row J C K :=
  match js with
  | [] => LinearEquiv.refl K _
  | i :: is => (localEquiv i half hh).trans (spectrum is half hh)

theorem spectrum_comm_sign (js : List J) (j : J) (hn : j ∉ js) (half : K)
    (hh : 2 * half = 1) (f : Row J C K) :
    spectrum js half hh (fun x => sign j x * f x) = fun x => sign j x * spectrum js half hh f x := by
  induction js generalizing f with
  | nil => rfl
  | cons i is ih =>
    have hne : j ≠ i := fun h => hn (List.mem_cons.mpr (.inl h))
    have hrest : j ∉ is := fun h => hn (List.mem_cons.mpr (.inr h))
    change spectrum is half hh (localEquiv i half hh _) = _
    rw [local_comm_sign hne.symm]
    exact ih hrest _

/-- A single equivalence simultaneously diagonalizes all swaps on the list. -/
theorem spectrum_diagonal (js : List J) (half : K) (hh : 2 * half = 1) (hn : js.Nodup)
    {j : J} (hj : j ∈ js) (f : Row J C K) :
    spectrum js half hh (swapRow j f) = fun x => sign j x * spectrum js half hh f x := by
  induction js generalizing f with
  | nil => simp at hj
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hj with rfl | hmem
    · change spectrum is half hh (localEquiv j half hh _) = _
      rw [local_diagonal]
      exact spectrum_comm_sign is j hi half hh _
    · have hne : i ≠ j := fun h => hi (h ▸ hmem)
      change spectrum is half hh (localEquiv i half hh _) = _
      rw [local_comm_swap hne]
      exact ih his hmem _

end SwapSpectrum

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSwapRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable abbrev BasisIndex (m : ℕ) := Fin (2 ^ primeRepairExtensionExponent 2 m)

noncomputable abbrev order (m : ℕ) := countPencilOrder 2 m
noncomputable abbrev clock (m : ℕ) := primeClockDigits 2 m (order m)
noncomputable abbrev width (m : ℕ) := primePredictorRows 2 m (order m)
noncomputable abbrev checks (m : ℕ) := countRepairChecks 2 m ((order m) ^ clock m)
noncomputable abbrev Pattern (m : ℕ) := Fin m → ZMod 2

variable {R} {m : ℕ}

noncomputable def pattern {C : Type*} [LinearOrder C] (a : Address (Fin m) C) : Pattern m :=
  fun j => if (a j).2 < (a j).1 then 1 else 0

/-- The product of the query swaps, in ordinary coordinates. -/
noncomputable def swapAll {C : Type*} (a : Address (Fin m) C) : Address (Fin m) C := fun j => (a j).swap

theorem swapFold (js : List (Fin m)) {C : Type*} {K : Type*} (hn : js.Nodup)
    (f : Row (Fin m) C K) (x : Address (Fin m) C) :
    js.foldr swapRow f x = f (fun i => if i ∈ js then (x i).swap else x i) := by
  induction js generalizing x with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    change js.foldr swapRow f (swap j x) = _
    rw [ih hn']
    congr 1
    funext i
    by_cases h : i = j
    · subst i; simp [hj]
    · simp [h, swap_other h]

theorem mix_spectral {E V ν : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (S : V ≃ₗ[E] (ν → E)) {r s : ℕ} (H : Matrix (Fin r) (Fin s) E)
    (x : Fin s → V) (i : Fin r) (ω : ν) :
    S (repairMixRows H x i) ω = (H *ᵥ fun j => S (x j) ω) i := by
  simp [repairMixRows, mulVec, dotProduct, Finset.sum_apply]

theorem hermite_from_pattern {E V ν κ : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    {W s ℓ : ℕ} (u : E) (S : V ≃ₗ[E] (ν → E)) (k : ν → κ)
    (H : Matrix (Fin s) (Fin W) E) (p : κ → Fin W → E) (z : κ → E)
    (T : κ → ((Fin s → E) × (Fin s → E)) →ₗ[E] ((Fin s → E) × (Fin s → E)))
    (hT : ∀ v (x : Fin W → E) i,
      let t := T v (H *ᵥ (p v * x), H *ᵥ x)
      (p v i - u * (p v i ^ (ℓ+1) - p v i)) * x i - p v i * (Hᵀ *ᵥ t.1) i +
        (Hᵀ *ᵥ t.2) i = z v * x i)
    (P : (Fin W → V) → Fin W → V)
    (hP : ∀ y i ω, S (P y i) ω = p (k ω) i * S (y i) ω) (x : Fin W → V) (i : Fin W) (ω : ν) :
    S (hermiteRepairProgram ℓ u P S H (T ∘ k) x i) ω = z (k ω) * S (x i) ω := by
  have hiter (t : ℕ) (y : Fin W → V) : S (P^[t] y i) ω = p (k ω) i ^ t * S (y i) ω := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', hP, ih, pow_succ', mul_assoc]
  have hs := hT (k ω) (fun j => S (x j) ω) i
  dsimp only [hermiteRepairProgram]
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mix_spectral, hP, hiter, ordinaryRepairTable, LinearEquiv.apply_symm_apply, Function.comp_apply]
  convert hs using 1
  all_goals try with_reducible_and_instances rfl
  ring_nf
  rfl

/-- Four evaluations of the binary predictor use four times the clock order in pencil stages. -/
theorem pencil_stages_le (hm : 2 ≤ m) :
    4 * (order m : ℝ) ≤ 64 * Real.sqrt ((m : ℝ) * Real.log (2 * m)) + 16 := by
  have ht := countRepair_stages_le (ℓ := 2) (by decide) hm
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht]

end SwapRepair

end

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

/-- Every coefficient in the repair row stores a full power basis. -/
noncomputable abbrev componentWidth (m : ℕ) := Fintype.card (SwapRepair.BasisIndex m)

noncomputable abbrev independentRows (m : ℕ) := SwapRepair.width m * componentWidth m
noncomputable abbrev correctedRows (m : ℕ) := SwapRepair.checks m * componentWidth m

theorem independentRows_pos (m : ℕ) : 0 < independentRows m := by
  simp only [independentRows, componentWidth, SwapRepair.width, SwapRepair.BasisIndex,
    primePredictorRows, Fintype.card_fin, countPencilOrder]
  positivity

theorem correctedRows_le (m : ℕ) : 2 * m^3 * correctedRows m ≤ independentRows m := by
  change 2 * m^3 * (SwapRepair.checks m * componentWidth m) ≤ _
  rw [← mul_assoc, Nat.mul_comm (2*m^3)]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

theorem order_time (m : ℕ) (hm : 2 ≤ m) :
    ((4 * SwapRepair.order m : ℕ) : ℝ) ≤ 80 * Real.sqrt (m*(1+Real.log m)) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm.trans' (by decide : 1 ≤ 2)
  have hmpos : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  have hlog : Real.log (2*m) ≤ 1+Real.log m := by
    rw [Real.log_mul (by norm_num) hmpos.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hmpos.le)
  have hs1 : 1 ≤ Real.sqrt (m*(1+Real.log m)) := by
    simpa using (Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hm'
      (by linarith [Real.log_nonneg hm'] : 1 ≤ 1+Real.log m)))
  have h := SwapRepair.pencil_stages_le hm
  push_cast
  linarith

theorem reserve_contraction {p : ℕ} (hp : 0 < p) {α γ : ℝ} (hag : γ < α)
    (hg : 1/2 + (3*p-1)/(p:ℝ)^2 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, (2:ℝ)^k ≤ 2*(m:ℝ)^((p^2:ℕ):ℝ)⁻¹ →
      2*(m:ℝ)^γ + 2*(((2*p-1)*(2^k)^(2*p-1) : ℕ) : ℝ) < (m:ℝ)^α := by
  let h := 2*p-1
  let s := p^2
  let C := (h:ℝ)*2^h
  have h' : (h:ℝ) = 2*p-1 := by
    dsimp [h]; rw [Nat.cast_sub (by omega : 1 ≤ 2*p)]; push_cast <;> ring
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hβ : ((s:ℝ)⁻¹ * h) ≤ γ := by
    have h : ((2*p-1:ℝ)/(p:ℝ)^2) ≤ (3*p-1)/(p:ℝ)^2 := by
      gcongr; linarith
    rw [h']
    simp only [s,Nat.cast_pow]
    linarith only [h, hg, show 0 ≤ (1:ℝ)/2 by norm_num,
      show ((p:ℝ)^2)⁻¹ * (2*p-1) = (2*p-1)/(p:ℝ)^2 by ring]
  have ht : Tendsto (fun m : ℕ => (m : ℝ)^(α-γ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hag)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (2+2*C), eventually_ge_atTop (1:ℕ)] with m hm hm1
  intro k hk
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0:ℝ) < m := zero_lt_one.trans_le h1
  have haz : ((h*(2^k)^h : ℕ):ℝ) ≤ C*(m:ℝ)^γ := by
    push_cast
    have hz : ((m:ℝ)^((s:ℝ)⁻¹))^h = (m:ℝ)^((s:ℝ)⁻¹*h) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]
    calc
      _ ≤ (h:ℝ)*(2*(m:ℝ)^((s:ℝ)⁻¹))^h := by gcongr
      _ = C*(m:ℝ)^((s:ℝ)⁻¹*h) := by rw [mul_pow, hz]; dsimp [C] <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hβ)
        dsimp [C] <;> positivity
  calc
    _ ≤ (2+2*C)*(m:ℝ)^γ := by change 2*(m:ℝ)^γ + 2*((h*(2^k)^h : ℕ):ℝ) ≤ _; linarith
    _ < (m:ℝ)^(α-γ)*(m:ℝ)^γ := mul_lt_mul_of_pos_right hm (Real.rpow_pos_of_pos hmpos _)
    _ = _ := by rw [← Real.rpow_add hmpos, sub_add_cancel]

end Interchange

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

open IntegerMultiplication

noncomputable section

variable {J : Type} [DecidableEq J] {d p : ℕ}

noncomputable def before (i : Fin d) : List (Fin d) := (Finset.Iio i).toList

end
end InterchangeTriangular

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBeadConvert
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- The field element chosen for each binary input bit. -/
noncomputable def fieldBit (p : ℕ) (b : Bool) : ZMod p := b.toNat

end InterchangeBeadConvert

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBeadThreshold
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Staff

theorem realized_power {I : Type} {r : Regime I} {f : I → ℕ}
    (hf : Realizes r f) (k : ℕ) : Realizes r (fun i => f i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Realizes.fix (r:=r) 1)
  | succ k ih => simpa only [pow_succ] using ih.times hf

end InterchangePayload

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

variable {a c e m : ℕ}

/-- The original position of a difference coordinate in the first wing. -/
noncomputable def earlyReserve (hce : c + e = a) (i : Fin e) : Fin (a + m + a) :=
  ⟨c + i.val, by omega⟩

theorem earlyReserve_injective (hce : c + e = a) :
    Function.Injective (earlyReserve (m := m) hce) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

end InterchangeSlots

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageConjugate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving occupied reserve coordinates in a complete tape address

The physical reserve pivots exchange the early difference fields with a
matched set of late reserve fields.  Reading the active query after this
exchange is a reshuffle of the original active coordinates. Undoing the
pivots restores the original contents of every displaced late field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open NearSquareRoot.InterchangeSlots

variable {a c e m p : ℕ} {R : Type}

/-- The coordinate of the original `a+2` vector occupying a given position
of the rectangle's `c+(2+e)` vector. -/
noncomputable def shuffle (hce : c+e=a) : Fin (c+(2+e)) ≃ Fin (a+2) where
  toFun i := ⟨if i.val < c then i.val else if i.val < c+2 then a+(i.val-c) else i.val-2,
    by split_ifs <;> omega⟩
  invFun k := ⟨if k.val < c then k.val else if k.val < a then k.val+2 else c+(k.val-a),
    by split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv k := by apply Fin.ext; dsimp only; split_ifs <;> omega

theorem shuffle_first (hce : c+e=a) (i : Fin c) :
    shuffle hce (Fin.castAdd (2+e) i) = Fin.castAdd 2 (Fin.cast hce (Fin.castAdd e i)) := by
  apply Fin.ext
  simp [shuffle,i.isLt]

theorem shuffle_middle (hce : c+e=a) (k : Fin 2) :
    shuffle hce (Fin.natAdd c (Fin.castAdd e k)) = Fin.natAdd a k := by
  apply Fin.ext
  simp [shuffle,show c+k.val < c+2 by omega]

theorem shuffle_last (hce : c+e=a) (l : Fin e) :
    shuffle hce (Fin.natAdd c (Fin.natAdd 2 l)) = Fin.castAdd 2 (Fin.cast hce (Fin.natAdd c l)) := by
  apply Fin.ext
  simp [shuffle,show ¬c+(2+l.val) < c+2 by omega]
  omega

/-- Linear coordinate reindexing, available in every residue ring. -/
noncomputable def shuffleLinear (K R : Type) [Semiring K] [AddCommMonoid R] [Module K R] (hce : c+e=a) :
    (Fin (a+2) → R) ≃ₗ[K] (Fin (c+(2+e)) → R) where
  toFun z := z ∘ shuffle hce
  invFun z := z ∘ (shuffle hce).symm
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Apply the reserve basis change to the first block of the original query vector. -/
noncomputable def reserveBlock (P : (Fin a → R) → Fin a → R) (z : Fin (a+2) → R) : Fin (a+2) → R :=
  Fin.append (P (z ∘ Fin.castAdd 2)) (z ∘ Fin.natAdd a)

/-- The field vector after preparation, expressed in physical `C, H, N, E`
order. The dimensions `a` and `c+e` can be propositionally equal. -/
theorem reserveBlock_shuffle (hce : c+e=a)
    (P : (Fin a → R) → Fin a → R) (z : Fin (a+2) → R) :
    reserveBlock P z ∘ shuffle hce =
      Fin.append (fun i => P (z ∘ Fin.castAdd 2) (Fin.cast hce (Fin.castAdd e i)))
        (Fin.append (z ∘ Fin.natAdd a)
          (fun k => P (z ∘ Fin.castAdd 2) (Fin.cast hce (Fin.natAdd c k)))) := by
  funext i
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun j => ?_) (fun k => ?_)) i
  · simp [reserveBlock,shuffle_first]
  · simp [reserveBlock,shuffle_middle]
  · simp [reserveBlock,shuffle_last]

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeEndpoint
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common address coordinates on a directed rectangle

After orienting the two fields at each endpoint, every mutual Gram block is
the identity. Abstractly, each readout is a left inverse to *every* embedding.
The resulting coordinate system arranges the common complement early, the
two query fields in the middle, and the differences of the oriented vectors
late. This order permits earlier fields to control changes to later fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

variable {K V R I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R]

/-- Differences of all oriented endpoint embeddings from the reference. -/
noncomputable def differenceSpace (emb : I → R →ₗ[K] V) (ref : I) : Submodule K V :=
  ⨆ i, LinearMap.range (emb i - emb ref)

theorem differenceSpace_le_ker (emb : I → R →ₗ[K] V) (read : I → V →ₗ[K] R)
    (h : ∀ i j x, read i (emb j x) = x) (ref i : I) :
    differenceSpace emb ref ≤ LinearMap.ker (read i) := by
  refine iSup_le fun j _ ⟨x, hx⟩ => ?_
  rw [← hx]
  simp [h]

/-- Coordinates of the change of oriented pair, expressed in the late reserve. -/
noncomputable def differenceMap (emb : I → R →ₗ[K] V) (ref i : I) :
    R →ₗ[K] differenceSpace emb ref :=
  (emb i - emb ref).codRestrict _ fun x =>
    (le_iSup (fun j => LinearMap.range (emb j - emb ref)) i) ⟨x, rfl⟩

/-- The common layout is an actual coordinate isomorphism. Its middle block
is the reference pair and its late block is the entire difference space. -/
theorem exists_commonCoordinates (emb : I → R →ₗ[K] V) (read : I → V →ₗ[K] R)
    (h : ∀ i j x, read i (emb j x) = x) (ref : I) :
    ∃ C : Submodule K V, ∃ common : (C × R × differenceSpace emb ref) ≃ₗ[K] V,
      ∀ c m e, common (c, m, e) = (c : V) + (emb ref m + e) := by
  classical
  let E := differenceSpace emb ref
  let U := LinearMap.range (emb ref) ⊔ E
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let g : (C × R × E) →ₗ[K] V := C.subtype.coprod ((emb ref).coprod E.subtype)
  have hker : E ≤ LinearMap.ker (read ref) := differenceSpace_le_ker emb read h ref ref
  have hi : Function.Injective g := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    rintro ⟨c, m, e⟩ hx
    change (c : V) + (emb ref m + (e : V)) = 0 at hx
    have hu : emb ref m + (e : V) ∈ U := Submodule.add_mem_sup ⟨m, rfl⟩ e.property
    have hc : (c : V) = 0 := by
      have hcu : (c : V) ∈ U := by
        rw [eq_neg_of_add_eq_zero_left hx]
        exact U.neg_mem hu
      exact hC.disjoint.le_bot ⟨hcu, c.property⟩
    have hre : read ref (e : V) = 0 := hker e.property
    have hx' : emb ref m + (e : V) = 0 := by simpa [hc] using hx
    have hm : m = 0 := by
      simpa [h, hre] using congrArg (read ref) hx'
    have he : (e : V) = 0 := by simpa [hm] using hx'
    exact Prod.ext (Subtype.ext hc) (Prod.ext hm (Subtype.ext he))
  have hs : Function.Surjective g := by
    intro v
    have hv : v ∈ C ⊔ U := by rw [hC.symm.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, u, hu, hcu⟩ := Submodule.mem_sup.mp hv
    obtain ⟨m', ⟨m, hm⟩, e, he, hme⟩ := Submodule.mem_sup.mp hu
    exact ⟨(⟨c,hc⟩, m, ⟨e,he⟩), by change c + (emb ref m + e) = v; rw [hm, hme, hcu]⟩
  exact ⟨C, LinearEquiv.ofBijective g ⟨hi, hs⟩, fun _ _ _ => rfl⟩

section Shear

variable {C E : Type*} [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]

/-- Query-dependent lower triangular change to the shared layout. The early
coordinates stay fixed. The middle coordinates only read the early block.
The late coordinates add a shift controlled by the updated middle block. -/
noncomputable def endpointShear (g : C →ₗ[K] R) (d : R →ₗ[K] E) :
    (C × R × E) ≃ₗ[K] (C × R × E) where
  toFun := fun (c,m,e) => (c, m - g c, e + d (m - g c))
  invFun := fun (c,m,e) => (c, m + g c, e - d m)
  left_inv := by rintro ⟨c,m,e⟩; simp
  right_inv := by rintro ⟨c,m,e⟩; simp
  map_add' := by
    rintro ⟨c,m,e⟩ ⟨c',m',e'⟩
    simp [map_sub]
    constructor <;> abel
  map_smul' := by
    rintro a ⟨c,m,e⟩
    simp [smul_sub, smul_add]

end Shear

/-- At an endpoint the lower triangular change followed by the common layout
expresses the lifted complement, that endpoint's main fields, and the late
reserve. The two query fields are arbitrary coordinates of the type `R`. -/
theorem common_endpointShear (emb : I → R →ₗ[K] V) (read : I → V →ₗ[K] R)
    (ref i : I) (C : Submodule K V)
    (common : (C × R × differenceSpace emb ref) ≃ₗ[K] V)
    (hc : ∀ c m e, common (c,m,e) = (c : V) + (emb ref m + e))
    (c : C) (m : R) (e : differenceSpace emb ref) :
    common (endpointShear ((read i).comp C.subtype) (differenceMap emb ref i) (c,m,e)) =
      ((c : V) - emb i (read i c)) + emb i m + (e : V) := by
  change common (c, m - read i c, e + differenceMap emb ref i (m - read i c)) = _
  rw [hc]
  change (c : V) + (emb ref (m - read i c) + ((e : V) +
    (emb i (m - read i c) - emb ref (m - read i c)))) = _
  rw [map_sub (emb i)]
  abel

/-- The lifted early coordinates together with the late coordinates give all
of the endpoint's reserved fields. This identifies the endpoint change that
is prepared once before the individual queries are run. -/
theorem exists_reserveCoordinates (emb : I → R →ₗ[K] V) (read : I → V →ₗ[K] R)
    (h : ∀ i j x, read i (emb j x) = x) (ref i : I) (C : Submodule K V)
    (common : (C × R × differenceSpace emb ref) ≃ₗ[K] V)
    (hc : ∀ c m e, common (c,m,e) = (c : V) + (emb ref m + e)) :
    ∃ reserve : (C × differenceSpace emb ref) ≃ₗ[K] LinearMap.ker (read i),
      ∀ c e, (reserve (c,e) : V) = ((c : V) - emb i (read i c)) + e := by
  let E := differenceSpace emb ref
  let lift := C.subtype - (emb i).comp ((read i).comp C.subtype)
  let F := (endpointShear ((read i).comp C.subtype) (differenceMap emb ref i)).trans common
  have hF (c : C) (m : R) (e : E) :
      F (c,m,e) = ((c : V) - emb i (read i c)) + emb i m + (e : V) :=
    common_endpointShear emb read ref i C common hc c m e
  have he (e : E) : read i (e : V) = 0 := differenceSpace_le_ker emb read h ref i e.property
  let g := (lift.coprod E.subtype).codRestrict (LinearMap.ker (read i)) (by
    rintro ⟨c,e⟩
    change read i (((c : V) - emb i (read i c)) + (e : V)) = 0
    simp [h, he])
  have hzero (c : C) (e : E) : F (c,0,e) = (g (c,e) : V) := by
    rw [hF, map_zero, add_zero]
    rfl
  have hi : Function.Injective g := by
    rintro ⟨c,e⟩ ⟨c',e'⟩ hce
    have hp := F.injective ((hzero c e).trans ((congrArg Subtype.val hce).trans (hzero c' e').symm))
    exact Prod.ext (congrArg (fun v : C × R × E => v.1) hp) (congrArg (fun v => v.2.2) hp)
  have hs : Function.Surjective g := by
    rintro ⟨v, hv⟩
    obtain ⟨⟨c,m,e⟩, hce⟩ := F.surjective v
    have hm : m = 0 := by
      have hr := congrArg (read i) hce
      rw [hF] at hr
      simpa [h, he, show read i v = 0 from hv] using hr
    subst m
    exact ⟨(c,e), Subtype.ext ((hzero c e).symm.trans hce)⟩
  exact ⟨LinearEquiv.ofBijective g ⟨hi, hs⟩, fun _ _ => rfl⟩


/-- Exact occupied reserve layout in the rational Gram realization for these endpoints. -/
noncomputable def HasGramLayout {h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (far : U → U → Prop) [DecidableRel far] (p : ℕ)
    (labels : I → Fin h → U) (side : I → Bool) (ref : I) : Prop :=
    let emb := fun i => gramEmbed (side i) (labels i)
    let read := fun i => gramRead (fun u v => if far u v then 1 else 0) p (side i) (labels i)
    let E := differenceSpace emb ref
    ∃ C : Submodule ℚ (GramIndex h U → ℚ),
    ∃ common : (C × (Bool → ℚ) × E) ≃ₗ[ℚ] (GramIndex h U → ℚ),
    ∃ reserve : (i : I) → (C × E) ≃ₗ[ℚ] LinearMap.ker (read i),
      Module.finrank ℚ C + Module.finrank ℚ E = h * Fintype.card U ∧
      (∀ c m e, common (c,m,e) = (c : GramIndex h U → ℚ) + (emb ref m + e)) ∧
      ∀ i c m e, common (endpointShear ((read i).comp C.subtype) (differenceMap emb ref i) (c,m,e))
        = (reserve i (c,e) : GramIndex h U → ℚ) + emb i m

/-- The common and endpoint layouts of a rectangle of the explicit rational
Gram realization. The two reserves use exactly the number of coordinates
available outside the two main fields. Both maps operate on occupied data;
their equivalence proofs apply to every choice of field values. -/
theorem gram_rectangle_layout {h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (far : U → U → Prop) [DecidableRel far] {p : ℕ} (hp : 0 < p)
    (labels : I → Fin h → U) (side : I → Bool) (ref : I)
    (counts : ∀ i j, (Finset.univ.filter fun k => far (labels i k) (labels j k)).card =
      if side i = side j then 0 else p) :
    HasGramLayout far p labels side ref := by
  classical
  dsimp only [HasGramLayout]
  let emb := fun i => gramEmbed (side i) (labels i)
  let read := fun i => gramRead (fun u v => if far u v then 1 else 0) p (side i) (labels i)
  have hall (i j : I) (x : Bool → ℚ) : read i (emb j x) = x := by
    exact LinearMap.congr_fun
      (gramRead_comp_embed_farCount far hp (side i) (side j) _ _ (counts i j)) x
  obtain ⟨C, common, hc⟩ := exists_commonCoordinates emb read hall ref
  choose reserve hr using fun i => exists_reserveCoordinates emb read hall ref i C common hc
  refine ⟨C, common, reserve, ?_, hc, ?_⟩
  · have hd := common.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_bool, card_gramIndex] at hd
    change Module.finrank ℚ C + Module.finrank ℚ (differenceSpace emb ref) = h * Fintype.card U
    omega
  · intro i c m e
    rw [common_endpointShear emb read ref i C common hc, hr]
    abel

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeEndpointMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address program for the query-dependent endpoint change

In coordinates for the early, main, and late fields, the endpoint map consists
of two shears. Their product has an identity diagonal. Each update reads only
its target and fields before it in physical order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix

variable {K : Type*} [CommRing K] {c b e : ℕ}

/-- Concatenate the early reserve, the two main fields, and the late reserve. -/
noncomputable def endpointFields {α : Type*} (x : Fin c → α) (m : Fin b → α) (z : Fin e → α) :
    Fin (c + (b + e)) → α := Fin.append x (Fin.append m z)

/-- Matrix of `(x,m,z) ↦ (x,m-Gx,z+D(m-Gx))` in physical block order. -/
noncomputable def endpointMatrix (G : Matrix (Fin b) (Fin c) K) (D : Matrix (Fin e) (Fin b) K) :
    Matrix (Fin (c + (b+e))) (Fin (c + (b+e))) K :=
  Matrix.of (endpointFields
    (fun i => endpointFields ((1 : Matrix (Fin c) (Fin c) K) i) 0 0)
    (fun i => endpointFields ((-G) i) ((1 : Matrix (Fin b) (Fin b) K) i) 0)
    (fun i => endpointFields ((-(D * G)) i) (D i) ((1 : Matrix (Fin e) (Fin e) K) i)))

theorem dot_endpointFields (u x : Fin c → K) (v m : Fin b → K) (w z : Fin e → K) :
    dotProduct (Fin.append u (Fin.append v w)) (Fin.append x (Fin.append m z)) =
      dotProduct u x + (dotProduct v m + dotProduct w z) := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem endpointMatrix_mulVec (G : Matrix (Fin b) (Fin c) K) (D : Matrix (Fin e) (Fin b) K)
    (x : Fin c → K) (m : Fin b → K) (z : Fin e → K) :
    endpointMatrix G D *ᵥ endpointFields x m z =
      endpointFields x (m - G *ᵥ x) (z + D *ᵥ (m - G *ᵥ x)) := by
  have hone {k : ℕ} (v : Fin k → K) (i : Fin k) :
      (1 : Matrix (Fin k) (Fin k) K) i ⬝ᵥ v = v i := congrFun (Matrix.one_mulVec v) i
  have hneg {s t : ℕ} (A : Matrix (Fin s) (Fin t) K) (v : Fin t → K) (i : Fin s) :
      (-A) i ⬝ᵥ v = -(A *ᵥ v) i := congrFun (Matrix.neg_mulVec v A) i
  ext i
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) i
  all_goals
    simp only [Matrix.mulVec, endpointMatrix, of_apply, endpointFields, Fin.append_left,
      Fin.append_right]
    rw [dot_endpointFields]
  · simp [hone]
  · simp [hone, hneg, sub_eq_add_neg, add_comm]
  · rw [hone, hneg, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    change -((D * G) *ᵥ x) i + ((D *ᵥ m) i + z i) =
      z i + ((D *ᵥ m) i - ((D * G) *ᵥ x) i)
    abel

theorem endpointMatrix_diagonal (G : Matrix (Fin b) (Fin c) K) (D : Matrix (Fin e) (Fin b) K)
    (i : Fin (c + (b + e))) : endpointMatrix G D i i = 1 := by
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) i <;>
    simp [endpointMatrix, endpointFields]

theorem endpointMatrix_lower (G : Matrix (Fin b) (Fin c) K) (D : Matrix (Fin e) (Fin b) K) :
    (endpointMatrix G D).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  revert hij
  revert j
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) i <;>
    intro j <;>
    refine Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) j <;>
    simp only [endpointMatrix, endpointFields, of_apply, Fin.append_left, Fin.append_right,
      Matrix.one_apply, Pi.zero_apply, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] <;>
    intros <;> (try split_ifs) <;> (try rfl) <;> (try simp_all) <;> omega

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeEndpointBases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bases for the three blocks of a rectangle address

For a rectangle the early and late bases are chosen once, uniformly over the
endpoints. The two main coordinates have order false, true. Packing the
coordinates as one vector is a linear equivalence on the occupied fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix Module

noncomputable section

/-- Concatenating two complete coordinate blocks is an invertible change of layout. -/
noncomputable def appendCoordinates (a b : ℕ) :
    ((Fin a → ℚ) × (Fin b → ℚ)) ≃ₗ[ℚ] (Fin (a+b) → ℚ) where
  toFun x := Fin.append x.1 x.2
  invFun x := (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a)
  left_inv := by rintro ⟨x,y⟩; exact Prod.ext (funext (Fin.append_left x y)) (funext (Fin.append_right x y))
  right_inv _ := Fin.append_castAdd_natAdd
  map_add' := by
    intro x y
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_smul' := by
    intro k x
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i

variable (C E : Type*) [AddCommGroup C] [Module ℚ C] [Module.Finite ℚ C]
  [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]

/-- The designated physical order of the query's pair of main fields. -/
noncomputable def mainCoordinates : (Bool → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  { toFun := fun m => m ∘ finTwoEquiv
    invFun := fun z => z ∘ finTwoEquiv.symm
    left_inv := fun m => funext fun i => congrArg m (finTwoEquiv.apply_symm_apply i)
    right_inv := fun z => funext fun i => congrArg z (finTwoEquiv.symm_apply_apply i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem mainCoordinates_apply (m : Bool → ℚ) (j : Fin 2) :
    mainCoordinates m j = m (finTwoEquiv j) := rfl

/-- Encode an early reserve, main-field pair, and late reserve into the
physical order used by the lower triangular address program. -/
noncomputable def endpointCoordinates :
    (C × (Bool → ℚ) × E) ≃ₗ[ℚ] (Fin (finrank ℚ C + (2 + finrank ℚ E)) → ℚ) :=
  ((Module.finBasis ℚ C).equivFun.prodCongr
      ((mainCoordinates.prodCongr (Module.finBasis ℚ E).equivFun).trans
        (appendCoordinates 2 (finrank ℚ E)))).trans (appendCoordinates _ _)

noncomputable def middleBasis : Basis (Fin 2) ℚ (Bool → ℚ) :=
  Basis.ofEquivFun mainCoordinates

/-- Matrix of the change from early to main coordinates in the concrete layout. -/
noncomputable def earlyMatrix (g : C →ₗ[ℚ] Bool → ℚ) : Matrix (Fin 2) (Fin (finrank ℚ C)) ℚ :=
  LinearMap.toMatrix (Module.finBasis ℚ C) middleBasis g

/-- Matrix of the change from main to late coordinates in the concrete layout. -/
noncomputable def lateMatrix (d : (Bool → ℚ) →ₗ[ℚ] E) : Matrix (Fin (finrank ℚ E)) (Fin 2) ℚ :=
  LinearMap.toMatrix middleBasis (Module.finBasis ℚ E) d

theorem earlyMatrix_mulVec (g : C →ₗ[ℚ] Bool → ℚ) (c : C) :
    earlyMatrix C g *ᵥ ((Module.finBasis ℚ C).equivFun c) = mainCoordinates (g c) := by
  simpa only [earlyMatrix, ← Basis.equivFun_apply, middleBasis, Basis.equivFun_ofEquivFun] using
    (g.toMatrix_mulVec_repr (Module.finBasis ℚ C) middleBasis c)

theorem lateMatrix_mulVec (d : (Bool → ℚ) →ₗ[ℚ] E) (m : Bool → ℚ) :
    lateMatrix E d *ᵥ (mainCoordinates m) = (Module.finBasis ℚ E).equivFun (d m) := by
  simpa only [lateMatrix, ← Basis.equivFun_apply, middleBasis, Basis.equivFun_ofEquivFun] using
    (d.toMatrix_mulVec_repr middleBasis (Module.finBasis ℚ E) m)

/-- In the chosen bases the rational endpoint equivalence is represented by the
unit lower triangular matrix for both orientations and every address. -/
theorem endpointMatrix_coordinates (g : C →ₗ[ℚ] Bool → ℚ) (d : (Bool → ℚ) →ₗ[ℚ] E)
    (x : C × (Bool → ℚ) × E) :
    endpointMatrix (earlyMatrix C g) (lateMatrix E d) *ᵥ endpointCoordinates C E x =
      endpointCoordinates C E (endpointShear g d x) := by
  rcases x with ⟨c,m,e⟩
  change endpointMatrix (earlyMatrix C g) (lateMatrix E d) *ᵥ
    endpointFields ((Module.finBasis ℚ C).equivFun c) (mainCoordinates m) ((Module.finBasis ℚ E).equivFun e) =
    endpointFields ((Module.finBasis ℚ C).equivFun c) (mainCoordinates (m - g c)) ((Module.finBasis ℚ E).equivFun (e + d (m - g c)))
  rw [endpointMatrix_mulVec, earlyMatrix_mulVec, ← map_sub, lateMatrix_mulVec, map_add]

/-- Packing the endpoint's original occupied reserve into the chosen coordinates.
This equivalence is independent of the query. -/
noncomputable def reserveFieldCoordinates {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (reserve : (C × E) ≃ₗ[ℚ] Z) : Z ≃ₗ[ℚ] (Fin (finrank ℚ C + finrank ℚ E) → ℚ) :=
  (reserve.symm.trans ((Module.finBasis ℚ C).equivFun.prodCongr (Module.finBasis ℚ E).equivFun)).trans
    (appendCoordinates _ _)

end

section OriginalReserve

variable {h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
variable (far : U → U → Prop) [DecidableRel far] (p : ℕ)

/-- Flipping the orientation merely exchanges the two readouts. The original
reserve subspace is shared at every use of a given label. -/
theorem gramRead_ker_orientation (s : Bool) (v : Fin h → U) :
    LinearMap.ker (gramRead (fun u u' => if far u u' then 1 else 0) p s v) =
      LinearMap.ker (gramRead (fun u u' => if far u u' then 1 else 0) p false v) := by
  cases s with
  | false => rfl
  | true =>
    ext x
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    constructor <;> intro hx b <;> cases b
    · exact hx true
    · exact hx false
    · exact hx true
    · exact hx false

/-- A single unoriented original reserve has exactly `h * card U` coordinates. -/
theorem finrank_gramReserve (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U) :
    finrank ℚ (LinearMap.ker (gramRead (fun u u' => if far u u' then 1 else 0) p false v))
      = h * Fintype.card U := by
  let read := gramRead (fun u u' => if far u u' then 1 else 0) p false v
  have hsur : Function.Surjective read := fun m => ⟨gramEmbed false v m, LinearMap.congr_fun
    (gramRead_comp_embed_farCount far hp false false v v (by simp [hir])) m⟩
  have hd := read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hd
  simp only [Module.finrank_pi, Fintype.card_bool, card_gramIndex] at hd
  change finrank ℚ (LinearMap.ker read) = h * Fintype.card U
  omega

/-- This basis is selected once for each label, independently of rectangles and
of source or destination orientation. -/
noncomputable def labelReserveBasis (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U) :
    Basis (Fin (h * Fintype.card U)) ℚ
      (LinearMap.ker (gramRead (fun u u' => if far u u' then 1 else 0) p false v)) :=
  Module.finBasisOfFinrankEq ℚ _ (finrank_gramReserve far p hp hir v)

theorem castCoordinates {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {P Q : Submodule ℚ V} (h : P = Q) (e : W ≃ₗ[ℚ] P) (x : W) :
    ((e.trans (LinearEquiv.ofEq P Q h) x : Q) : V) = ((e x : P) : V) := rfl

/-- Read the original occupied reserve vector in an endpoint's orientation.
The equality of kernels above means its ambient value stays fixed. -/
noncomputable def originalReserve (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U) (s : Bool) :
    (Fin (h * Fintype.card U) → ℚ) ≃ₗ[ℚ]
      LinearMap.ker (gramRead (fun u u' => if far u u' then 1 else 0) p s v) :=
  (labelReserveBasis far p hp hir v).equivFun.symm.trans
    (LinearEquiv.ofEq _ _ (gramRead_ker_orientation far p s v).symm)

theorem originalReserve_orientation (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U)
    (s : Bool) (x : Fin (h * Fintype.card U) → ℚ) :
    (originalReserve far p hp hir v s x : GramIndex h U → ℚ) =
      ((labelReserveBasis far p hp hir v).equivFun.symm x : GramIndex h U → ℚ) := by
  exact castCoordinates (gramRead_ker_orientation far p s v).symm (labelReserveBasis far p hp hir v).equivFun.symm x

/-- One common decoder and a single reserve preparation at each incident label
work for every main-coordinate pair on that rectangle. The reserve input is
always expressed in the original basis of the label. The query uses only the
two unit triangular shear blocks after preparation. -/
theorem finite_gram_layout {I : Type*} (hp : 0 < p) (hir : ∀ u, ¬far u u)
    (labels : I → Fin h → U) (side : I → Bool) (ref : I)
    (hlayout : HasGramLayout far p labels side ref) :
    ∃ c e : ℕ, c + e = h * Fintype.card U ∧
    ∃ common : (Fin (c+(2+e)) → ℚ) ≃ₗ[ℚ] (GramIndex h U → ℚ),
    ∃ prepare : I → (Fin (h * Fintype.card U) → ℚ) ≃ₗ[ℚ] (Fin (c+e) → ℚ),
    ∃ G : I → Matrix (Fin 2) (Fin c) ℚ, ∃ D : I → Matrix (Fin e) (Fin 2) ℚ,
    ∀ i z m,
      let packed := (appendCoordinates c e).symm (prepare i z)
      common (endpointMatrix (G i) (D i) *ᵥ endpointFields packed.1 (mainCoordinates m) packed.2) =
        ((labelReserveBasis far p hp hir (labels i)).equivFun.symm z : GramIndex h U → ℚ) +
          gramEmbed (side i) (labels i) m := by
  let emb := fun i => gramEmbed (side i) (labels i)
  let read := fun i => gramRead (fun u u' => if far u u' then 1 else 0) p (side i) (labels i)
  let E := differenceSpace emb ref
  obtain ⟨C, common, reserve, hsize, _, hreal⟩ := hlayout
  let g (i) := (read i).comp C.subtype
  let d (i) := differenceMap emb ref i
  let orig (i) := originalReserve far p hp hir (labels i) (side i)
  refine ⟨finrank ℚ C, finrank ℚ E, hsize, (endpointCoordinates C E).symm.trans common,
    fun i => (orig i).trans (reserveFieldCoordinates C E (reserve i)), fun i => earlyMatrix C (g i),
    fun i => lateMatrix E (d i), ?_⟩
  intro i z m
  let ce := (reserve i).symm (orig i z)
  have hcf : reserve i (ce.1, ce.2) = orig i z := (reserve i).apply_symm_apply _
  have hpacked : (appendCoordinates _ _).symm
        (reserveFieldCoordinates C E (reserve i) (orig i z)) =
      ((Module.finBasis ℚ C).equivFun ce.1, (Module.finBasis ℚ E).equivFun ce.2) := by
    change (appendCoordinates _ _).symm (appendCoordinates _ _ _) = _
    exact (appendCoordinates _ _).symm_apply_apply _
  dsimp only [LinearEquiv.trans_apply]
  rw [hpacked]
  change common ((endpointCoordinates C E).symm
      (endpointMatrix (earlyMatrix C (g i)) (lateMatrix E (d i)) *ᵥ
        endpointCoordinates C E (ce.1,m,ce.2))) = _
  rw [endpointMatrix_coordinates, LinearEquiv.symm_apply_apply, hreal, hcf]
  exact congrArg (· + _) (originalReserve_orientation far p hp hir (labels i) (side i) z)

end OriginalReserve

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLayouts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Label coordinates and the commuting rectangle address maps

An original label stores the full reserve in one fixed basis. Reversing the
orientation exchanges only the two main fields of the query. The coordinates
of a rectangle are related to these label coordinates by its query-independent
reserve preparation and the unit lower triangular endpoint change.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Module Matrix

noncomputable section

/-- A split readout gives coordinates consisting of its kernel and the oriented main pair. -/
noncomputable def splitRead {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup M] [Module K M] (read : V →ₗ[K] M) (emb : M →ₗ[K] V)
    (h : Function.LeftInverse read emb) : (LinearMap.ker read × M) ≃ₗ[K] V where
  toFun x := (x.1 : V) + emb x.2
  invFun y := (⟨y - emb (read y), by simp [LinearMap.mem_ker, h _]⟩, read y)
  left_inv x := by
    rcases x with ⟨z,m⟩
    have hz : read (z : V) = 0 := z.property
    exact Prod.ext (Subtype.ext <| by simp [hz, h _]) (by simp [hz, h _])
  right_inv y := by simp
  map_add' x y := by simp; abel
  map_smul' _ _ := by simp [smul_add]

variable {h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
variable (far : U → U → Prop) [DecidableRel far] (p : ℕ)

local notation "reserveWidth" => h * Fintype.card U

/-- The original source or destination address in the global Gram coordinates.
All endpoints for this label use the same original reserve basis. -/
noncomputable def labelCoordinates (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U) (side : Bool) :
    ((Fin reserveWidth → ℚ) × (Bool → ℚ)) ≃ₗ[ℚ] (GramIndex h U → ℚ) :=
  ((originalReserve far p hp hir v side).prodCongr (LinearEquiv.refl ℚ _)).trans <|
    splitRead (gramRead (fun u u' => if far u u' then 1 else 0) p side v)
      (gramEmbed side v) fun x => LinearMap.congr_fun
        (gramRead_comp_embed_farCount far hp side side v v (by simp [hir])) x

theorem labelCoordinates_apply (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U)
    (side : Bool) (z : Fin reserveWidth → ℚ) (m : Bool → ℚ) :
    labelCoordinates far p hp hir v side (z,m) =
      ((labelReserveBasis far p hp hir v).equivFun.symm z : GramIndex h U → ℚ) +
        gramEmbed side v m := by
  change (originalReserve far p hp hir v side z : GramIndex h U → ℚ) + _ = _
  exact congrArg (· + gramEmbed side v m) (originalReserve_orientation far p hp hir v side z)

omit [Fintype U] in
theorem gramEmbed_flip (v : Fin h → U) (m : Bool → ℚ) :
    gramEmbed true v (fun b => m (!b)) = gramEmbed false v m := by
  simp [gramEmbed, Fintype.linearCombination_apply, add_comm]

/-- The diagonal source-to-destination transport is exactly the query swap on
the pair; every coordinate of the original reserve stays fixed. -/
theorem labelCoordinates_diagonal (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U)
    (z : Fin reserveWidth → ℚ) (m : Bool → ℚ) :
    (labelCoordinates far p hp hir v true).symm (labelCoordinates far p hp hir v false (z,m)) =
      (z,fun b => m (!b)) := by
  apply (labelCoordinates far p hp hir v true).injective
  rw [LinearEquiv.apply_symm_apply, labelCoordinates_apply, labelCoordinates_apply,
    gramEmbed_flip]


/-- Physical order of the original active fields: early reserve, first main field,
second main field. -/
noncomputable def unpackQuery (a : ℕ) : (Fin (a + 2) → ℚ) ≃ₗ[ℚ] ((Fin a → ℚ) × (Bool → ℚ)) :=
  (appendCoordinates a 2).symm.trans ((LinearEquiv.refl ℚ _).prodCongr mainCoordinates.symm)

/-- One fixed ordering of the ambient Gram coordinates for all rectangles and labels. -/
noncomputable def gramOrder (h : ℕ) (U : Type*) [Fintype U] :
    (GramIndex h U → ℚ) ≃ₗ[ℚ] (Fin (h * Fintype.card U + 2) → ℚ) :=
  LinearEquiv.piCongrLeft' ℚ (fun _ => ℚ)
    (Fintype.equivFinOfCardEq (by rw [card_gramIndex, add_comm]))

/-- The source and destination changes as square address matrices on their occupied
fields. The ordering of the common address does not depend on the orientation. -/
noncomputable def labelAddress (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U) (side : Bool) :
    (Fin (reserveWidth+2) → ℚ) ≃ₗ[ℚ] (Fin (reserveWidth+2) → ℚ) :=
  ((unpackQuery reserveWidth).trans (labelCoordinates far p hp hir v side)).trans (gramOrder h U)

/-- Swap the last two active coordinates. -/
noncomputable def flipQuery (a : ℕ) : Equiv.Perm (Fin (a+2)) :=
  Equiv.swap (Fin.natAdd a 0) (Fin.natAdd a 1)

theorem unpack_flip (a : ℕ) (x : Fin (a+2) → ℚ) :
    unpackQuery a (x ∘ flipQuery a) =
      ((unpackQuery a x).1,fun b => (unpackQuery a x).2 (!b)) := by
  apply Prod.ext
  · funext i
    change x (Equiv.swap _ _ (Fin.castAdd 2 i)) = x (Fin.castAdd 2 i)
    rw [Equiv.swap_apply_of_ne_of_ne]
    all_goals intro h; have hh := congrArg Fin.val h; simp at hh; omega
  · funext b
    cases b
    · change x ((Equiv.swap _ _) (Fin.natAdd a (0 : Fin 2))) = x (Fin.natAdd a 1)
      rw [Equiv.swap_apply_left]
    · change x ((Equiv.swap _ _) (Fin.natAdd a (1 : Fin 2))) = x (Fin.natAdd a 0)
      rw [Equiv.swap_apply_right]

theorem labelAddress_diagonal (hp : 0 < p) (hir : ∀ u, ¬far u u) (v : Fin h → U)
    (x : Fin (reserveWidth+2) → ℚ) :
    (labelAddress far p hp hir v true).symm (labelAddress far p hp hir v false x) =
      x ∘ flipQuery reserveWidth := by
  apply (labelAddress far p hp hir v true).injective
  rw [LinearEquiv.apply_symm_apply]
  simp only [labelAddress, LinearEquiv.trans_apply]
  apply (gramOrder h U).congr_arg
  change labelCoordinates far p hp hir v false (unpackQuery reserveWidth x) =
    labelCoordinates far p hp hir v true (unpackQuery reserveWidth (x ∘ flipQuery reserveWidth))
  rw [unpack_flip]
  exact ((LinearEquiv.apply_symm_apply _ _).symm.trans (congrArg
    (labelCoordinates far p hp hir v true)
    (labelCoordinates_diagonal far p hp hir v (unpackQuery reserveWidth x).1 (unpackQuery reserveWidth x).2)))

/-- Rectangle coordinates after the query-independent preparation. The difference
block has moved past the main coordinates and its displaced spares are spectators. -/
noncomputable def preparedQuery {a c e : ℕ} (prepare : (Fin a → ℚ) ≃ₗ[ℚ] (Fin (c+e) → ℚ)) :
    (Fin (a+2) → ℚ) ≃ₗ[ℚ] (Fin (c+(2+e)) → ℚ) :=
  (appendCoordinates a 2).symm.trans <|
    ((prepare.trans (appendCoordinates c e).symm).prodCongr (LinearEquiv.refl ℚ _)).trans <|
    (LinearEquiv.prodAssoc ℚ (Fin c → ℚ) (Fin e → ℚ) (Fin 2 → ℚ)).trans <|
    ((LinearEquiv.refl ℚ _).prodCongr ((LinearEquiv.prodComm ℚ _ _).trans
      (appendCoordinates 2 e))).trans (appendCoordinates c _)

/-- The lower triangular endpoint part as an automorphism over any commutative ring. -/
noncomputable def endpointAddress {R : Type*} [CommRing R] {c b e : ℕ}
    (G : Matrix (Fin b) (Fin c) R) (D : Matrix (Fin e) (Fin b) R) :
    (Fin (c+(b+e)) → R) ≃ₗ[R] (Fin (c+(b+e)) → R) :=
  (endpointMatrix G D).toLinearEquiv' (IsUnit.nonempty_invertible
    ((Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [Matrix.det_of_isLowerTriangular _ (endpointMatrix_lower G D)]
      simp [endpointMatrix_diagonal]))).some

@[simp] theorem endpointAddress_apply {R : Type*} [CommRing R] {c b e : ℕ}
    (G : Matrix (Fin b) (Fin c) R) (D : Matrix (Fin e) (Fin b) R) (x : Fin (c+(b+e)) → R) :
    endpointAddress G D x = endpointMatrix G D *ᵥ x := rfl

/-- Commutative address diagram of a Gram rectangle, with the same global source
and destination used at every incidence of the same oriented label. -/
theorem rectangle_address_diagram {I : Type*} (hp : 0 < p) (hir : ∀ u, ¬far u u)
    (labels : I → Fin h → U) (side : I → Bool) (ref : I)
    (hrect : HasGramLayout far p labels side ref) :
    ∃ c e : ℕ, c + e = reserveWidth ∧
    ∃ common : (Fin (c+(2+e)) → ℚ) ≃ₗ[ℚ] (Fin (reserveWidth+2) → ℚ),
    ∃ prepare : I → (Fin reserveWidth → ℚ) ≃ₗ[ℚ] (Fin (c+e) → ℚ),
    ∃ G : I → Matrix (Fin 2) (Fin c) ℚ, ∃ D : I → Matrix (Fin e) (Fin 2) ℚ,
      ∀ i, (preparedQuery (prepare i)).trans ((endpointAddress (G i) (D i)).trans common) =
        labelAddress far p hp hir (labels i) (side i) := by
  obtain ⟨c,e,hd,common,prep,G,D,hg⟩ := finite_gram_layout far p hp hir labels side ref hrect
  refine ⟨c,e,hd,common.trans (gramOrder h U),prep,G,D, fun i => ?_⟩
  apply LinearEquiv.ext
  intro x
  simp only [labelAddress, LinearEquiv.trans_apply]
  apply (gramOrder h U).congr_arg
  let z := ((unpackQuery reserveWidth) x).1
  let m := ((unpackQuery reserveWidth) x).2
  change common (endpointMatrix (G i) (D i) *ᵥ preparedQuery (prep i) x) =
    labelCoordinates far p hp hir (labels i) (side i) (z,m)
  rw [labelCoordinates_apply, ← hg i z m]
  congr 2
  have hm : mainCoordinates m = ((appendCoordinates reserveWidth 2).symm x).2 :=
    LinearEquiv.apply_symm_apply _ _
  rw [hm]
  rfl

end

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStagePrepare
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Original and rectangle basis changes in the physical field order

Changing basis in the original reserve is independent of the queried main
pair. The subsequent physical pivot list places precisely the `preparedQuery`
coordinates in the selected slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open NearSquareRoot.Interchange

variable {a c e m : ℕ} {K R : Type} [Semiring K] [AddCommMonoid R] [Module K R]

/-- Interpret the prepared reserve block in its original set of physical slots. -/
noncomputable def reserveMap (hce : c+e=a) (P : (Fin a → R) ≃ₗ[K] (Fin (c+e) → R)) :
    (Fin a → R) ≃ₗ[K] (Fin a → R) :=
  P.trans {
    toFun := fun v i => v (Fin.cast hce.symm i)
    invFun := fun v i => v (Fin.cast hce i)
    left_inv := fun v => by funext i; simp
    right_inv := fun v => by funext i; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem preparedQuery_eq_shuffle (hce : c+e=a)
    (P : (Fin a → ℚ) ≃ₗ[ℚ] (Fin (c+e) → ℚ)) (z : Fin (a+2) → ℚ) :
    preparedQuery P z = reserveBlock (reserveMap hce P) z ∘ shuffle hce := by
  rw [reserveBlock_shuffle]
  rfl

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arbitrary field transpositions using the P192 opposite-wing pivot

For two fields on the same wing the pivot sequence passes through an occupied
field on the other wing and restores its original contents. There is no
requirement for a spare zero coordinate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangePivot

variable {J : Type} [DecidableEq J] {p : ℕ}

theorem relay {X : Type} [DecidableEq X] {s t r : X}
    (ht : t ≠ s) (htr : t ≠ r) (u : X) :
    Equiv.swap s r (Equiv.swap r t (Equiv.swap s r u)) = Equiv.swap s t u := by
  let e := Equiv.swap s r
  have h := Equiv.congr_fun (Equiv.symm_trans_swap_trans r t e) u
  simpa [e, Equiv.swap_apply_of_ne_of_ne ht htr] using h

end InterchangePivot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Star batches for rational coordinate changes

In Gaussian pivot elimination an entire row-clearing or column-clearing batch
has a common source or a common target. It therefore needs only one move of
the center to an extreme physical position and one move back. The number
of such batches grows linearly with the number of address fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix Matrix.TransvectionStruct Sum

/-- Every elementary addition in a batch uses the same destination or the
same source coordinate. -/
noncomputable def IsStar {I : Type*} (s : List (TransvectionStruct I ℚ)) : Prop :=
  (∃ i, ∀ a ∈ s, a.i = i) ∨ (∃ j, ∀ a ∈ s, a.j = j)

theorem isStar_singleton {I : Type*} (t : TransvectionStruct I ℚ) :
    IsStar [t] := Or.inl ⟨t.i, by simp⟩

theorem pivot_nonzero_stars {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : M (inr ()) (inr ()) ≠ 0) :
    ∃ L R : List (TransvectionStruct (Fin r ⊕ Unit) ℚ),
      IsStar L ∧ IsStar R ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (R.map toMatrix).prod) := by
  let L : List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
    List.ofFn fun i : Fin r =>
      ⟨inl i, inr (), by simp, -M (inl i) (inr ()) / M (inr ()) (inr ())⟩
  let R : List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
    List.ofFn fun i : Fin r =>
      ⟨inr (), inl i, by simp, -M (inr ()) (inl i) / M (inr ()) (inr ())⟩
  refine ⟨L, R, Or.inr ⟨inr (), ?_⟩, Or.inl ⟨inr (), ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rfl
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rfl
  · have hL : L.map toMatrix = Pivot.listTransvecCol M := by
      simp [L, Pivot.listTransvecCol, Function.comp_def]
    have hR : R.map toMatrix = Pivot.listTransvecRow M := by
      simp [R, Pivot.listTransvecRow, Function.comp_def]
    rw [hL, hR]
    exact Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M hM

/-- One Gaussian elimination step has at most three common-center batches,
including the initial pivot repair when the bottom-right entry is zero. -/
theorem pivot_stars {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    ∃ L R : List (List (TransvectionStruct (Fin r ⊕ Unit) ℚ)),
      (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧ L.length + R.length ≤ 3 ∧
      IsTwoBlockDiagonal ((L.flatten.map toMatrix).prod * M * (R.flatten.map toMatrix).prod) := by
  by_cases hd : IsTwoBlockDiagonal M
  · exact ⟨[], [], by simp, by simp, by simp, by simpa using hd⟩
  by_cases hz : M (inr ()) (inr ()) = 0
  · have h : ∃ i : Fin r, M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0 := by
      contrapose! hd
      constructor
      · ext i u
        cases u
        exact (hd i).1
      · ext u i
        cases u
        exact (hd i).2
    obtain ⟨i, h | h⟩ := h
    · let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inr (), inl i, by simp, 1⟩
      have hp : (t.toMatrix * M) (inr ()) (inr ()) ≠ 0 := by
        simpa [t, hz] using h
      obtain ⟨l, r, hl, hr, hblock⟩ := pivot_nonzero_stars _ hp
      refine ⟨[l, [t]], [r], by simp [hl, isStar_singleton], by simpa, by simp, ?_⟩
      simpa [Matrix.mul_assoc] using hblock
    · let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inl i, inr (), by simp, 1⟩
      have hp : (M * t.toMatrix) (inr ()) (inr ()) ≠ 0 := by
        simpa [t, hz] using h
      obtain ⟨l, r, hl, hr, hblock⟩ := pivot_nonzero_stars _ hp
      refine ⟨[l], [[t],r], by simpa, by simp [hr, isStar_singleton], by simp, ?_⟩
      simpa [Matrix.mul_assoc] using hblock
  · obtain ⟨l, r, hl, hr, hblock⟩ := pivot_nonzero_stars M hz
    exact ⟨[l], [r], by simpa, by simpa, by simp, by simpa using hblock⟩

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarFactors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian elimination by batches of transvections

At most three new batches clear the last row and column. The batches on the
smaller matrix are then embedded in the remaining block. Counts are the numbers
of batches, independently of the number of transvections inside each batch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix Matrix.TransvectionStruct

noncomputable abbrev Batches (I : Type*) := List (List (TransvectionStruct I ℚ))

noncomputable def HasReduction {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℚ) (budget : ℕ) : Prop :=
  ∃ (L R : Batches I) (D : I → ℚ),
    (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧ L.length + R.length ≤ budget ∧
    (L.flatten.map toMatrix).prod * M * (R.flatten.map toMatrix).prod = diagonal D

theorem star_map {I J : Type*} {s : List (TransvectionStruct I ℚ)} (h : IsStar s)
    (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) : IsStar (s.map f) := by
  obtain ⟨i, hi'⟩ | ⟨i, hj'⟩ := h
  · left
    refine ⟨g i, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hi, hi' y hy]
  · right
    refine ⟨g i, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hj, hj' y hy]

theorem stars_map {I J : Type*} {L : Batches I} (h : ∀ s ∈ L, IsStar s)
    (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) :
    ∀ s ∈ L.map (List.map f), IsStar s := by
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
  exact star_map (h s₀ hs₀) f g hi hj

theorem lift_reduction {r : ℕ}
    (ih : ∀ M : Matrix (Fin r) (Fin r) ℚ, HasReduction M (3*r))
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) : HasReduction M (3*(r+1)) := by
  obtain ⟨L, R, hl, hr, hc, hd⟩ := pivot_stars M
  let N := (L.flatten.map toMatrix).prod * M * (R.flatten.map toMatrix).prod
  obtain ⟨L₀, R₀, D, hl₀, hr₀, hc₀, hD⟩ := ih (toBlocks₁₁ N)
  let c := N (.inr ()) (.inr ())
  let lift := List.map (sumInl Unit : TransvectionStruct (Fin r) ℚ → _)
  refine ⟨L₀.map lift ++ L, R ++ R₀.map lift, Sum.elim D (fun _ => c), ?_, ?_, ?_, ?_⟩
  · exact fun s hs => (List.mem_append.mp hs).elim
      (stars_map hl₀ _ Sum.inl (fun _ => rfl) (fun _ => rfl) _) (hl _)
  · exact fun s hs => (List.mem_append.mp hs).elim (hr _)
      (stars_map hr₀ _ Sum.inl (fun _ => rfl) (fun _ => rfl) _)
  · simp only [List.length_append, List.length_map]
    omega
  · suffices (L₀.flatten.map (toMatrix ∘ sumInl Unit)).prod * N *
          (R₀.flatten.map (toMatrix ∘ sumInl Unit)).prod = diagonal (Sum.elim D fun _ => c) by
      simpa only [lift, List.flatten_append, ← List.map_flatten, List.map_append,
        List.map_map, List.prod_append, N, Matrix.mul_assoc] using this
    have hblocks : N = fromBlocks (toBlocks₁₁ N) 0 0 (diagonal fun _ => c) := by
      conv_lhs => rw [← fromBlocks_toBlocks N]
      rw [show toBlocks₁₂ N = 0 from hd.1, show toBlocks₂₁ N = 0 from hd.2]
      rfl
    calc
      _ = fromBlocks ((L₀.flatten.map toMatrix).prod * toBlocks₁₁ N *
          (R₀.flatten.map toMatrix).prod) 0 0 (diagonal fun _ => c) := by
        conv_lhs => rw [hblocks]
        rw [sumInl_toMatrix_prod_mul, mul_sumInl_toMatrix_prod]
      _ = _ := by rw [hD]; simp

theorem reindex_reduction {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (M : Matrix I I ℚ) (e : I ≃ J) {k : ℕ}
    (h : HasReduction (reindexAlgEquiv ℚ _ e M) k) : HasReduction M k := by
  obtain ⟨L, R, D, hl, hr, hc, hd⟩ := h
  let pull := List.map (reindexEquiv e.symm : TransvectionStruct J ℚ → _)
  refine ⟨L.map pull, R.map pull, D ∘ e, ?_, ?_, by simpa only [List.length_map] using hc, ?_⟩
  · exact stars_map hl _ e.symm (fun _ => rfl) (fun _ => rfl)
  · exact stars_map hr _ e.symm (fun _ => rfl) (fun _ => rfl)
  · have he : M = reindexAlgEquiv ℚ _ e.symm (reindexAlgEquiv ℚ _ e M) := by simp
    rw [he]
    simp_rw [pull, ← List.map_flatten, List.map_map, toMatrix_reindexEquiv_prod, ← map_mul, hd]
    simp

theorem finite_reduction (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) :
    HasReduction M (3*r) := by
  induction r with
  | zero => exact ⟨[], [], fun _ => 1, by simp, by simp, by simp, Subsingleton.elim _ _⟩
  | succ r ih =>
    let e : Fin (r+1) ≃ Fin r ⊕ Unit := Fintype.equivOfCardEq (by simp)
    exact reindex_reduction M e (lift_reduction ih _)

/-- On a matrix with `d` field indices, at most `3*d` common-source or
common-target batches and one pointwise diagonal suffice for elimination. -/
theorem diagonalize_stars {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℚ) :
    ∃ (L R : List (List (TransvectionStruct I ℚ))) (D : I → ℚ),
      (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧
      L.length + R.length ≤ 3 * Fintype.card I ∧
      (L.flatten.map toMatrix).prod * M * (R.flatten.map toMatrix).prod = diagonal D :=
  reindex_reduction M (Fintype.equivFin I) (finite_reduction _ _)

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reconstructing an address map from star elimination

Row and column elimination gives a diagonal matrix. Undoing its transvections
in reverse order preserves the partition into batches with one common endpoint.
For a nonsingular address change, the resulting diagonal scalings are nonzero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix Matrix.TransvectionStruct

variable {I : Type*}

noncomputable abbrev T (I : Type*) := Matrix.TransvectionStruct I ℚ

noncomputable def undoBatch (s : List (T I)) := s.reverse.map TransvectionStruct.inv

noncomputable def undoBatches (L : List (List (T I))) := L.reverse.map undoBatch

theorem flatten_undoBatches (L : List (List (T I))) :
    (undoBatches L).flatten = L.flatten.reverse.map TransvectionStruct.inv := by
  rw [List.reverse_flatten, List.map_flatten]
  simp only [undoBatches, List.map_reverse, List.map_map, Function.comp_def]
  congr 3
  funext s
  exact List.map_reverse

theorem undoBatches_mem {P : List (T I) → Prop}
    (hP : ∀ s, P s → P (undoBatch s))
    {L : List (List (T I))} (hL : ∀ s ∈ L, P s) :
    ∀ s ∈ undoBatches L, P s := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact hP t (hL t (List.mem_reverse.mp ht))

theorem isStar_undoBatch {s : List (T I)} (hs : IsStar s) : IsStar (undoBatch s) := by
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ := hs
  · left
    refine ⟨i, fun t ht => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hi a (List.mem_reverse.mp ha)
  · right
    refine ⟨j, fun t ht => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hj a (List.mem_reverse.mp ha)

variable [Fintype I] [DecidableEq I]

/-- Undo an elimination and preserve the number of batches. -/
theorem product_of_diagonalization
    (M : Matrix I I ℚ) (L R : List (List (T I))) (D : I → ℚ)
    (he : (L.flatten.map toMatrix).prod * M * (R.flatten.map toMatrix).prod = diagonal D) :
    M = ((undoBatches L).flatten.map toMatrix).prod * diagonal D *
      ((undoBatches R).flatten.map toMatrix).prod := by
  simp only [flatten_undoBatches, List.map_map]
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, reverse_inv_prod_mul_prod, one_mul,
    Matrix.mul_assoc, prod_mul_reverse_inv_prod, mul_one]

/-- An invertible matrix can only have nonzero scalings in such a factorization. -/
theorem star_diagonal_ne_zero {M : Matrix I I ℚ} {L R : List (List (T I))} {D : I → ℚ}
    (hM : M.det ≠ 0) (he : M = (L.flatten.map toMatrix).prod * diagonal D *
      (R.flatten.map toMatrix).prod) : ∀ i, D i ≠ 0 := by
  have hd : (∏ i, D i) ≠ 0 := by
    simpa only [he, det_mul, det_toMatrix_prod, det_diagonal, one_mul, mul_one] using hM
  simpa only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] using hd

/-- Every rational address matrix is a diagonal between two lists of star batches.
The combined batch count is at most three per address field. An invertible
input yields invertible scalings at every coordinate. -/
theorem factor_stars (M : Matrix I I ℚ) :
    ∃ (L R : List (List (Matrix.TransvectionStruct I ℚ))) (D : I → ℚ),
      (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧
      L.length + R.length ≤ 3 * Fintype.card I ∧
      M = (L.flatten.map toMatrix).prod * diagonal D * (R.flatten.map toMatrix).prod ∧
      (IsUnit M → ∀ i, D i ≠ 0) := by
  obtain ⟨L, R, D, hL, hR, hb, he⟩ := diagonalize_stars M
  have hf := product_of_diagonalization M L R D he
  refine ⟨undoBatches L, undoBatches R, D, undoBatches_mem (P := IsStar) (fun _ => isStar_undoBatch) hL,
    undoBatches_mem (P := IsStar) (fun _ => isStar_undoBatch) hR, ?_, hf, ?_⟩
  · simpa only [undoBatches, List.length_map, List.length_reverse] using hb
  · intro hM
    exact star_diagonal_ne_zero ((hM.map Matrix.detMonoidHom).ne_zero) hf

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

open Matrix

section Blocks

variable {S : Type*} [CommRing S] {I J K L : Type*}

/-- Apply independent coordinate changes to two consecutive blocks. -/
noncomputable def sumAddress (e : (I → S) ≃ₗ[S] (J → S)) (g : (K → S) ≃ₗ[S] (L → S)) :
    (I ⊕ K → S) ≃ₗ[S] (J ⊕ L → S) :=
  ((LinearEquiv.sumArrowLequivProdArrow I K S S).trans (e.prodCongr g)).trans
    (LinearEquiv.sumArrowLequivProdArrow J L S S).symm

@[simp] theorem sumAddress_left (e : (I → S) ≃ₗ[S] (J → S)) (g : (K → S) ≃ₗ[S] (L → S))
    (x : I ⊕ K → S) (i : J) :
    sumAddress e g x (.inl i) = e (x ∘ Sum.inl) i := rfl

@[simp] theorem sumAddress_right (e : (I → S) ≃ₗ[S] (J → S)) (g : (K → S) ≃ₗ[S] (L → S))
    (x : I ⊕ K → S) (j : L) :
    sumAddress e g x (.inr j) = g (x ∘ Sum.inr) j := rfl

end Blocks

section Matrix

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] {R : Type} [CommRing R]

/-- Matrix in the coordinate bases of the two address spaces. -/
noncomputable abbrev addressMatrix {S : Type*} [CommRing S] (e : (I → S) ≃ₗ[S] (J → S)) : Matrix J I S :=
  LinearMap.toMatrix' e.toLinearMap

omit [Fintype K] [DecidableEq K] in
theorem addressMatrix_trans {S : Type*} [CommRing S]
    (e : (I → S) ≃ₗ[S] (J → S)) (g : (J → S) ≃ₗ[S] (K → S)) :
    addressMatrix (e.trans g) = addressMatrix g * addressMatrix e :=
  LinearMap.toMatrix'_comp _ _

theorem addressMatrix_inv_mul {S : Type*} [CommRing S] (e : (I → S) ≃ₗ[S] (J → S)) :
    addressMatrix e.symm * addressMatrix e = 1 := by
  rw [← addressMatrix_trans, LinearEquiv.self_trans_symm]
  exact LinearMap.toMatrix'_id

end Matrix

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational address changes with a physical support

A dense change costs at most eighteen recursive pivots per active coordinate.
A unit lower triangular change on physically ordered slots costs zero pivots.
A finite family of these changes can share one radix at every word length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Support

open Matrix

variable {J : Type} [DecidableEq J]

theorem mulVec_unitLower {S : Type} [CommRing S] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) S) (hl : A.IsLowerTriangular) (hd : ∀ i, A i i = 1)
    (x : Fin d → S) (i : Fin d) :
    (A *ᵥ x) i = x i + ∑ j ∈ Finset.Iio i, A i j * x j := by
  classical
  change ∑ j, A i j * x j = _
  rw [← Finset.sum_subset (Finset.subset_univ (insert i (Finset.Iio i))) (fun j _ hj => ?_),
    Finset.sum_insert (by simp), hd, one_mul]
  have hij : i < j := by simpa [not_or, lt_iff_le_and_ne] using hj
  rw [hl hij, zero_mul]

end Interchange.Support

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

variable {Row Query : Type*} [Fintype Row] [Fintype Query]

theorem sum_price {T : Type*} [Fintype T] (price : T → ℕ) {k : ℕ}
    (h : ∀ a, price a ≤ k) : ∑ a, price a ≤ Fintype.card T * k := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)

open Filter

end Interchange.StageLedger

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageScript
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed script for a bank of aligned streams

Every instruction has finite input and output register sets. A table inspects
the finite vector at one address. A route copies a selected register for each
output register and moves its contents by the supplied address permutation.
Instructions may freely change the register set between operations.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageScript

/-- The intermediate register types and their enumerations are part of the
finite program, independently of the length of each stream. -/
inductive Program (M E : Type) : Type → Type → Type 1 where
  | table {A B : Type} [Fintype A] [Fintype B] (op : (A → E) → B → E) : Program M E A B
  | route {A B : Type} [Fintype A] [Fintype B] (src : B → A) (move : B → M) : Program M E A B
  | seq {A B C : Type} (before : Program M E A B) (after : Program M E B C) : Program M E A C

variable {M E A B C : Type} {X : Type*}

/-- Forward execution. A route sends a record to its image under the move. -/
noncomputable def eval (perm : M → Equiv.Perm X) : {A B : Type} → Program M E A B → (A → X → E) → B → X → E
  | _, _, @Program.table _ _ _ _ _ _ op, v, b, x => op (fun a => v a x) b
  | _, _, @Program.route _ _ _ _ _ _ src move, v, b, x => v (src b) ((perm (move b)).symm x)
  | _, _, .seq before after, v, b, x => eval perm after (eval perm before v) b x

/-- Number of recursive field interchanges. The component layout programs
supply their individual prices. Copies and finite tables are local work. -/
noncomputable def cost (price : M → ℕ) : {A B : Type} → Program M E A B → ℕ
  | _, _, @Program.table _ _ _ _ _ _ _ => 0
  | _, _, @Program.route _ _ _ _ _ fb _ move => @Finset.sum _ ℕ _ (@Finset.univ _ fb) (fun b => price (move b))
  | _, _, .seq before after => cost price before + cost price after

@[simp] theorem eval_table [Fintype A] [Fintype B] (perm : M → Equiv.Perm X)
    (op : (A → E) → B → E) (v : A → X → E) (b : B) (x : X) :
    eval perm (.table op) v b x = op (fun a => v a x) b := rfl

@[simp] theorem eval_route [Fintype A] [Fintype B] (perm : M → Equiv.Perm X)
    (src : B → A) (move : B → M) (v : A → X → E) (b : B) (x : X) :
    eval perm (.route src move) v b x = v (src b) ((perm (move b)).symm x) := rfl

@[simp] theorem eval_seq (perm : M → Equiv.Perm X) (P : Program M E A B)
    (Q : Program M E B C) (v : A → X → E) :
    eval perm (.seq P Q) v = eval perm Q (eval perm P v) := rfl

@[simp] theorem cost_table [Fintype A] [Fintype B] (price : M → ℕ) (op : (A → E) → B → E) :
    cost price (.table op) = 0 := rfl

@[simp] theorem cost_route [Fintype A] [Fintype B] (price : M → ℕ) (src : B → A) (move : B → M) :
    cost price (E := E) (.route src move) = ∑ b, price (move b) := rfl

@[simp] theorem cost_seq (price : M → ℕ) (P : Program M E A B) (Q : Program M E B C) :
    cost price (.seq P Q) = cost price P + cost price Q := rfl

end Interchange.StageScript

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

open StageScript

variable (I J : H → L)

noncomputable def singletonValue (y : H → E) (w : L) : E := ∑ i, if w = J i then y i else 0

end Interchange.StageRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageReserveWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A supported word for the occupied-reserve exchange

Only the `e` exchanged fields on each wing participate. The dense piece
therefore costs at most `36 * e` pivots, independent of the intervening main
fields. The address identity includes all the fields outside the exchange.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open NearSquareRoot.InterchangeSlots NearSquareRoot.Interchange.Support

variable {c e a m : ℕ}

/-- Swapping the two complete coordinate blocks interchanges each occupied pair. -/
noncomputable def exchangeReservePairs (e : ℕ) : Equiv.Perm (Fin (e+e)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin e) (Fin e))).trans finSumFinEquiv

@[simp] theorem exchangeReservePairs_left (i : Fin e) :
    exchangeReservePairs e (Fin.castAdd e i) = Fin.natAdd e i := by
  simp only [exchangeReservePairs, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]

@[simp] theorem exchangeReservePairs_right (i : Fin e) :
    exchangeReservePairs e (Fin.natAdd e i) = Fin.castAdd e i := by
  simp only [exchangeReservePairs, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]

end InterchangeStageLift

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

variable {L B H Q : Type}
  [DecidableEq L]
  [Fintype L]
  [Fintype B]
  [Fintype H]
  [Fintype Q]
  {I J : H → L}

omit [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] in
theorem repeat_query (Row : Type) [Fintype Row] {T : Type} [Fintype T]
    (f : Q × T → ℕ) :
    (∑ a : Q × Row × T, f (a.1,a.2.2)) = Fintype.card Row * ∑ a, f a := by
  rw [Fintype.sum_prod_type (fun a : Q × Row × T => f (a.1,a.2.2)), Fintype.sum_prod_type f,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type (fun a : Row × T => f (q,a.2))]
  simp

open Filter

end Interchange.StageRoute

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
open SwapRepair

variable {K C Addr L B H : Type} [Field K] {m : ℕ}

noncomputable abbrev Index (m : ℕ) := Fin (SwapRepair.width m) × BasisIndex m
noncomputable abbrev ClockPos (m : ℕ) := Fin (clock m) → Fin (order m)
noncomputable abbrev rowIndex (m : ℕ) := clockShiftRowEquivFin 2 m (order m) (clock m)

end Interchange.PackedPencil

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeConfiguredBatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed control data and recursive cost of a Hamming interchange node

A single choice of rank minor, finite pencil, repair table and address atlas
serves every native input width. The stage price is computed on the actual
packed ground-field program and counts every independent basis component.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open OAI.LinearAlgebra.FiniteFourier Matrix StageRoute

noncomputable abbrev HammingLabels (p k : ℕ) := Label p (2^k)
noncomputable abbrev HammingRank (p k : ℕ) [Fact p.Prime] :=
  Fin (hammingLabelMatrix p (2^k)).rank
noncomputable abbrev hammingReserve (p k : ℕ) :=
  (2*p-1)*Fintype.card (Word p (2^k))

open Filter

end Interchange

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

noncomputable abbrev Op := ℕ × (Bool × ℕ) × (Bool × ℕ) × Bool × ℕ × ℕ
noncomputable abbrev Word := List Op
noncomputable abbrev tag (o : Op) := o.1
noncomputable abbrev target (o : Op) := o.2.1
noncomputable abbrev source (o : Op) := o.2.2.1
noncomputable abbrev negative (o : Op) := o.2.2.2.1
noncomputable abbrev numerator (o : Op) := o.2.2.2.2.1
noncomputable abbrev denominator (o : Op) := o.2.2.2.2.2

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasTypes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Flat storage of chart words and rectangular incidences -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Opcode

noncomputable def labelIdx (m L : ℕ) (s : Bool) (j v : ℕ) := (s.toNat * m + j) * L + v

noncomputable def commonIdx (m L T j t : ℕ) := 2 * m * L + j * T + t

noncomputable def prepareIdx (m L T : ℕ) (s : Bool) (v t : ℕ) :=
  2 * m * L + m * T + (s.toNat * L + v) * T + t

noncomputable def localIdx (m L T : ℕ) (s : Bool) (j v t : ℕ) :=
  2 * m * L + m * T + 2 * L * T + ((s.toNat * m + j) * L + v) * T + t

noncomputable def maskIdx (L T : ℕ) (s : Bool) (t v : ℕ) := (s.toNat * T + t) * L + v

noncomputable def chart (A : List Word) (i : ℕ) := A.getD i []

noncomputable def mask (bits : List Bool) (L T : ℕ) (s : Bool) (t v : ℕ) :=
  bits.getD (maskIdx L T s t v) false

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking and decoding address opcodes

The natural-number syntax uses a unique spelling for every typed instruction.
Validation restricts both indices, checks unit coefficients against the radix,
and distinguishes the missing coefficient from a span with positive numerator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode

noncomputable abbrev UnitFields (b : ℕ) (o : Op) : Prop :=
  numerator o ≠ 0 ∧ (numerator o).Coprime b ∧ denominator o ≠ 0 ∧ (denominator o).Coprime b

noncomputable abbrev ZeroFields (o : Op) : Prop :=
  negative o = false ∧ numerator o = 0 ∧ denominator o = 1

noncomputable abbrev Valid (b n : ℕ) (o : Op) : Prop :=
  (target o).2 < n ∧ (source o).2 < n ∧
    ((tag o = 0 ∧ source o = target o ∧ UnitFields b o) ∨
     (tag o = 1 ∧ (ZeroFields o ∨ UnitFields b o)) ∨
     (tag o = 2 ∧ (target o).1 = false ∧ (source o).1 = true ∧ ZeroFields o))

noncomputable abbrev Ordered (o : Op) : Prop :=
  tag o ≠ 1 ∨ ((source o).1 = false ∧ (target o).1 = true) ∨
    ((source o).1 = (target o).1 ∧ (source o).2 < (target o).2)

noncomputable def admissible (b n : ℕ) (w : Word) : Bool :=
  w.all fun o => decide (Valid b n o ∧ Ordered o)

noncomputable def price (w : Word) : ℕ := w.foldr (fun o c => (if tag o = 2 then 1 else 0) + c) 0

variable {b n : ℕ}

theorem members (w : Word) (h : admissible b n w = true) (o : Op) (ho : o ∈ w) :
    Valid b n o ∧ Ordered o :=
  of_decide_eq_true (List.all_eq_true.mp h o ho)


variable {X : Type*} [Primcodable X]

theorem primrec_checks {b n : X → ℕ} {o : X → Op}
    (hb : Primrec b) (hn : Primrec n) (ho : Primrec o) :
    PrimrecPred fun x => Valid (b x) (n x) (o x) ∧ Ordered (o x) := by
  have t : Primrec fun x => tag (o x) := Primrec.fst.comp ho
  have a : Primrec fun x => target (o x) := Primrec.fst.comp (Primrec.snd.comp ho)
  have k : Primrec fun x => source (o x) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  have cf := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  have sg : Primrec fun x => negative (o x) := Primrec.fst.comp cf
  have u : Primrec fun x => numerator (o x) := Primrec.fst.comp (Primrec.snd.comp cf)
  have d : Primrec fun x => denominator (o x) := Primrec.snd.comp (Primrec.snd.comp cf)
  have cpr {m : X → ℕ} (hm : Primrec m) : PrimrecPred fun x => (m x).Coprime (b x) :=
    Primrec.eq.comp (MinUncut.Preprocess.primrec_gcd.comp hm hb) (Primrec.const 1)
  have units : PrimrecPred fun x => UnitFields (b x) (o x) :=
    (Primrec.eq.comp u (Primrec.const 0)).not.and ((cpr u).and
      ((Primrec.eq.comp d (Primrec.const 0)).not.and (cpr d)))
  have zero : PrimrecPred fun x => ZeroFields (o x) :=
    (Primrec.eq.comp sg (Primrec.const false)).and ((Primrec.eq.comp u (Primrec.const 0)).and
      (Primrec.eq.comp d (Primrec.const 1)))
  have tagIs (i : ℕ) := Primrec.eq.comp t (Primrec.const i)
  have aIdx := Primrec.snd.comp a
  have kIdx := Primrec.snd.comp k
  have aWing := Primrec.fst.comp a
  have kWing := Primrec.fst.comp k
  have shape := ((tagIs 0).and ((Primrec.eq.comp k a).and units)).or
    (((tagIs 1).and (zero.or units)).or ((tagIs 2).and
      ((Primrec.eq.comp aWing (Primrec.const false)).and
        ((Primrec.eq.comp kWing (Primrec.const true)).and zero))))
  have order := (tagIs 1).not.or
    (((Primrec.eq.comp kWing (Primrec.const false)).and (Primrec.eq.comp aWing (Primrec.const true))).or
      ((Primrec.eq.comp kWing aWing).and (Primrec.nat_lt.comp kIdx aIdx)))
  exact ((Primrec.nat_lt.comp aIdx hn).and ((Primrec.nat_lt.comp kIdx hn).and shape)).and order

theorem primrec_admissible {b n : X → ℕ} {w : X → Word}
    (hb : Primrec b) (hn : Primrec n) (hw : Primrec w) :
    Primrec fun x => admissible (b x) (n x) (w x) := by
  let test (x : X) (o : Op) := decide (Valid (b x) (n x) o ∧ Ordered o)
  have step : Primrec₂ fun x (p : Op × Bool) => test x p.1 && p.2 :=
    (Primrec.and.comp (primrec_checks (hb.comp Primrec.fst) (hn.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).decide (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr hw (Primrec.const true) step).of_eq
  intro x
  change (w x).foldr (fun o s => test x o && s) true = (w x).all (test x)
  induction w x <;> simp [*]

theorem primrec_price : Primrec price := by
  apply Primrec.list_foldr (h := fun (_ : Word) (p : Op × ℕ) =>
    (if tag p.1 = 2 then 1 else 0) + p.2) Primrec.id (Primrec.const 0)
  exact (Primrec.nat_add.comp (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 2))
    (Primrec.const 1) (Primrec.const 0)) (Primrec.snd.comp Primrec.snd)).to₂

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeRat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed rational operands of the address-machine opcodes

The raw arithmetic stores a numerator as the difference of two natural numbers
and a positive denominator by its predecessor. Hence addition, multiplication and
comparison work on primitive-recursively coded triples, without normalization.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode

noncomputable abbrev Scalar := MinUncut.Preprocess.RawRat

namespace Scalar

open MinUncut.Preprocess

noncomputable abbrev val := RawRat.value
noncomputable abbrev zero : Scalar := RawRat.ofNat 0
noncomputable abbrev one : Scalar := RawRat.ofNat 1
noncomputable abbrev add := RawRat.add
noncomputable abbrev mul := RawRat.mul

/-- A zero denominator in a malformed instruction is interpreted as one. -/
noncomputable def ofRaw (negative : Bool) (num den : ℕ) : Scalar :=
  if negative then (0, num, den - 1) else (num, 0, den - 1)

/-- Equality of the rational values by two natural-number cross comparisons. -/
noncomputable def eqb (a b : Scalar) : Bool := decide (RawRat.le a b ∧ RawRat.le b a)

@[simp] theorem val_zero : val zero = 0 := by simp [val, zero]
@[simp] theorem val_one : val one = 1 := by simp [val, one]

@[simp] theorem val_add (a b : Scalar) : val (add a b) = val a + val b :=
  RawRat.value_add a b

@[simp] theorem val_mul (a b : Scalar) : val (mul a b) = val a * val b :=
  RawRat.value_mul a b

theorem val_ofRaw (negative : Bool) (num den : ℕ) (h : 0 < den) :
    val (ofRaw negative num den) = (if negative then -1 else 1 : ℚ) * num * (den : ℚ)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  cases negative <;> simp [ofRaw, val, RawRat.value, div_eq_mul_inv]

@[simp] theorem eqb_eq_true (a b : Scalar) : eqb a b = true ↔ val a = val b := by
  rw [eqb, decide_eq_true_eq, RawRat.le_iff, RawRat.le_iff]
  exact le_antisymm_iff.symm

theorem primrec_ofRaw : Primrec fun p : Bool × ℕ × ℕ => ofRaw p.1 p.2.1 p.2.2 := by
  have hn : Primrec fun p : Bool × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hd : Primrec fun p : Bool × ℕ × ℕ => p.2.2 - 1 :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    ((Primrec.const 0).pair (hn.pair hd)) (hn.pair ((Primrec.const 0).pair hd))

theorem primrec_add : Primrec₂ add := RawRat.primrec_add
theorem primrec_mul : Primrec₂ mul := RawRat.primrec_mul

theorem primrec_eqb : Primrec₂ eqb :=
  ((RawRat.primrec_le.comp Primrec.fst Primrec.snd).and
    (RawRat.primrec_le.comp Primrec.snd Primrec.fst)).decide.to₂

end Scalar
end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeCompute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive-recursive equality test for raw address words

Number first-wing coordinates from `0` to `n-1` and second-wing coordinates
from `n` to `2*n-1`. The interpreter stores one column at a time. Only the
changed coordinates are overwritten. Equality of the two resulting columns
uses the unreduced rational operands' cross products.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode

noncomputable def index (n : ℕ) (spot : Bool × ℕ) := bif spot.1 then n + spot.2 else spot.2

noncomputable def coefficient (o : Op) : Scalar := Scalar.ofRaw (negative o) (numerator o) (denominator o)

noncomputable def step (n : ℕ) (v : List Scalar) (o : Op) : List Scalar :=
  let i := index n (target o)
  let j := index n (source o)
  let a := v.getD i Scalar.zero
  let b := v.getD j Scalar.zero
  if tag o = 0 then v.set i (Scalar.mul (coefficient o) a)
  else if tag o = 1 then v.set i (Scalar.add a (Scalar.mul (coefficient o) b))
  else (v.set i b).set j a

noncomputable def basis (n j : ℕ) : List Scalar :=
  (List.range (2*n)).map fun i => if j = i then Scalar.one else Scalar.zero

noncomputable def column (n : ℕ) (w : Word) (j : ℕ) : List Scalar := w.foldl (step n) (basis n j)

noncomputable def equal (n : ℕ) (p q : Word) : Bool := (List.range (2*n)).all fun j =>
  let a := column n p j
  let b := column n q j
  (List.range (2*n)).all fun i => Scalar.eqb (a.getD i Scalar.zero) (b.getD i Scalar.zero)

variable {X : Type} [Primcodable X]

theorem pr_index {n : X → ℕ} {a : X → Bool × ℕ} (hn : Primrec n) (ha : Primrec a) :
    Primrec fun x => index (n x) (a x) :=
  Primrec.cond (Primrec.fst.comp ha) (Primrec.nat_add.comp hn (Primrec.snd.comp ha))
    (Primrec.snd.comp ha)

theorem pr_step {n : X → ℕ} {v : X → List Scalar} {o : X → Op}
    (hn : Primrec n) (hv : Primrec v) (ho : Primrec o) : Primrec fun x => step (n x) (v x) (o x) := by
  have hi := pr_index hn (Primrec.fst.comp (Primrec.snd.comp ho))
  have rest := Primrec.snd.comp (Primrec.snd.comp ho)
  have hj := pr_index hn (Primrec.fst.comp rest)
  have ha := (Primrec.list_getD Scalar.zero).comp hv hi
  have hb := (Primrec.list_getD Scalar.zero).comp hv hj
  have hc := Scalar.primrec_ofRaw.comp (Primrec.snd.comp rest)
  have put {a : X → List Scalar} {i : X → ℕ} {d : X → Scalar}
      (av : Primrec a) (iv : Primrec i) (dv : Primrec d) : Primrec fun x => (a x).set (i x) (d x) :=
    Primrec.list_set.comp av (iv.pair dv)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp ho) (Primrec.const 0))
    (put hv hi (Scalar.primrec_mul.comp hc ha))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp ho) (Primrec.const 1))
      (put hv hi (Scalar.primrec_add.comp ha (Scalar.primrec_mul.comp hc hb)))
      (put (put hv hi hb) hj ha))

theorem pr_dimension {n : X → ℕ} (hn : Primrec n) : Primrec fun x => 2*n x :=
  Primrec.nat_mul.comp (Primrec.const 2) hn

theorem pr_basis {n j : X → ℕ} (hn : Primrec n) (hj : Primrec j) :
    Primrec fun x => basis (n x) (j x) :=
  Primrec.list_map (Primrec.list_range.comp (pr_dimension hn)) (Primrec.ite
    (Primrec.eq.comp (hj.comp Primrec.fst) Primrec.snd) (Primrec.const Scalar.one)
    (Primrec.const Scalar.zero)).to₂

theorem pr_column {n j : X → ℕ} {w : X → Word} (hn : Primrec n) (hw : Primrec w) (hj : Primrec j) :
    Primrec fun x => column (n x) (w x) (j x) :=
  Primrec.list_foldl hw (pr_basis hn hj) (pr_step (hn.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_range_all {n : X → ℕ} {f : X → ℕ → Bool} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => (List.range (n x)).all (f x) := by
  have test : Primrec (fun z : List Bool => z.foldr Bool.and true) := Primrec.list_foldr Primrec.id
    (Primrec.const true) (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  apply (test.comp (Primrec.list_map (Primrec.list_range.comp hn) hf)).of_eq
  intro x
  induction List.range (n x) with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Uniform in the number of fields, both lengths, and every signed operand. -/
theorem primrec_equal {n : X → ℕ} {p q : X → Word} (hn : Primrec n) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun x => equal (n x) (p x) (q x) := by
  apply primrec_range_all (pr_dimension hn)
  unfold Primrec₂
  have a := pr_column (hn.comp Primrec.fst) (hp.comp Primrec.fst) (Primrec.snd (α:=X) (β:=ℕ))
  have b := pr_column (hn.comp Primrec.fst) (hq.comp Primrec.fst) (Primrec.snd (α:=X) (β:=ℕ))
  exact primrec_range_all (pr_dimension (hn.comp Primrec.fst)) (Scalar.primrec_eqb.comp
    ((Primrec.list_getD Scalar.zero).comp (a.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD Scalar.zero).comp (b.comp Primrec.fst) Primrec.snd)).to₂

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasCheck
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical tests for the stored rectangle diagrams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Opcode

noncomputable def allN (k : ℕ) (f : ℕ → Bool) := (List.range k).all f

noncomputable def sides (f : Bool → Bool) := f false && f true

noncomputable def shape (b a m : ℕ) (A : List Word) (limit i : ℕ) :=
  admissible b (a+m+a) (chart A i) && decide (price (chart A i) ≤ limit)

noncomputable def edge (a m L T : ℕ) (A : List Word) (s : Bool) (j v t : ℕ) :=
  equal (a+m+a) (chart A (prepareIdx m L T s v t) ++ chart A (localIdx m L T s j v t) ++
    chart A (commonIdx m L T j t)) (chart A (labelIdx m L s j v))

noncomputable def pivot (i : ℕ) : Op := (2,(false,i),(true,i),false,0,1)

noncomputable def diag (a m L : ℕ) (A : List Word) (j v : ℕ) :=
  equal (a+m+a) (pivot (a+j) :: chart A (labelIdx m L true j v)) (chart A (labelIdx m L false j v))

noncomputable def valid (b a m L T : ℕ) (bits : List Bool) (A : List Word) :=
  sides (fun s => allN m fun j => allN L fun v => shape b a m A (54*(a+2)) (labelIdx m L s j v)) &&
  allN m (fun j => allN T fun t => shape b a m A (54*(a+2)) (commonIdx m L T j t)) &&
  sides (fun s => allN L fun v => allN T fun t =>
    !mask bits L T s t v || shape b a m A (54*(a+2)) (prepareIdx m L T s v t)) &&
  sides (fun s => allN m fun j => allN L fun v => allN T fun t =>
    !mask bits L T s t v || (shape b a m A 0 (localIdx m L T s j v t) && edge a m L T A s j v t)) &&
  allN m (fun j => allN L fun v => diag a m L A j v)

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatPackingList
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing a sparse index set into a dense list

Each unused slot holds the same default used for out-of-bounds reads. A finite
enumeration of the occupied indices suffices to compute the packed list.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas.PackingList

variable {α β : Type*}

/-- The dense representation of an indexed family, padded with `d` at holes. -/
noncomputable def pack (d : β) (idx : α → ℕ) (N : ℕ) (w : α → β) : List β :=
  List.ofFn fun i : Fin N => Function.extend idx w (fun _ => d) i.val

@[simp] theorem length_pack (d : β) (idx : α → ℕ) (N : ℕ) (w : α → β) :
    (pack d idx N w).length = N := List.length_ofFn

theorem getD_pack (d : β) (idx : α → ℕ) (N : ℕ) (w : α → β)
    (hinj : Function.Injective idx) (x : α) (hx : idx x < N) :
    (pack d idx N w).getD (idx x) d = w x := by
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]
  simp [pack, hinj.extend_apply]

end FlatAtlas.PackingList

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasPacking
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing the four finite chart families into a flat opcode table

The four intervals have room for every tuple of indices. An endpoint with a
false incidence mask has no typed chart and its slot contains an empty word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Interchange Interchange.StageLedger

/-- Empty slots for nonincident rectangle endpoints are included in this capacity. -/
noncomputable def capacity (m L T : ℕ) := 2*m*L + m*T + 2*L*T + 2*m*L*T

variable {m L T : ℕ}

structure Code (α : Type) where
  size : ℕ
  index : α → ℕ
  bound : ∀ x, index x < size
  inj : Function.Injective index

noncomputable def finiteCode (n : ℕ) : Code (Fin n) := ⟨n, Fin.val, Fin.isLt, Fin.val_injective⟩
noncomputable def boolCode : Code Bool := ⟨2, Bool.toNat, Bool.toNat_lt, by decide⟩

noncomputable def product {α β : Type} (A : Code α) (B : Code β) : Code (α × β) where
  size := A.size * B.size
  index x := A.index x.1 * B.size + B.index x.2
  bound x := calc
    _ < A.index x.1 * B.size + B.size := Nat.add_lt_add_left (B.bound _) _
    _ = (A.index x.1 + 1) * B.size := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (A.bound _)
  inj := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    change A.index x * B.size + B.index y = A.index u * B.size + B.index v at h
    have hidx : B.index y = B.index v := by
      simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt (B.bound _)]
        using congrArg (· % B.size) h
    have hpos := Nat.zero_lt_of_lt (B.bound y)
    exact Prod.ext (A.inj (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_right_cancel (hidx ▸ h))))
      (B.inj hidx)

noncomputable def union {α β : Type} (A : Code α) (B : Code β) : Code (α ⊕ β) where
  size := A.size + B.size
  index := Sum.elim A.index (fun x => A.size + B.index x)
  bound
    | .inl x => (A.bound x).trans_le (Nat.le_add_right ..)
    | .inr x => Nat.add_lt_add_left (B.bound x) _
  inj := by
    rintro (x|x) (y|y) he <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (A.inj he)
    · have := A.bound x
      omega
    · have := A.bound y
      omega
    · exact congrArg Sum.inr (B.inj (Nat.add_left_cancel he))

noncomputable def restrict {α β : Type} (A : Code β) (f : α → β) (hf : Function.Injective f) : Code α :=
  ⟨A.size, A.index ∘ f, fun x => A.bound (f x), A.inj.comp hf⟩

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equivalence between numerical tests and the finite chart conditions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Interchange Interchange.StageLedger Opcode

theorem allN_iff {k : ℕ} {p : ℕ → Bool} : allN k p = true ↔ ∀ j : Fin k, p j = true := by
  simp only [allN, List.all_eq_true, List.mem_range]
  exact ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩

theorem sides_iff {p : Bool → Bool} : sides p = true ↔ ∀ s, p s = true := by
  simp only [sides, Bool.and_eq_true, Bool.forall_bool]

theorem guard_iff {p q : Bool} : (!p || q) = true ↔ (p = true → q = true) := by
  cases p <;> simp

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFlatAtlasPrimrec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursion of flat chart lookups -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatAtlas

open Opcode

variable {X : Type} [Primcodable X]

theorem primrec_toNat {s : X → Bool} (hs : Primrec s) : Primrec fun x => (s x).toNat := by
  apply (Primrec.cond hs (Primrec.const 1) (Primrec.const 0)).of_eq
  intro x
  cases s x <;> rfl

theorem primrec_labelIdx {m L j v : X → ℕ} {s : X → Bool}
    (hm : Primrec m) (hL : Primrec L) (hs : Primrec s) (hj : Primrec j) (hv : Primrec v) :
    Primrec fun x => labelIdx (m x) (L x) (s x) (j x) (v x) := by
  unfold labelIdx
  (repeat' first | assumption | exact Primrec.const _ | apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp | apply primrec_toNat)

theorem primrec_commonIdx {m L T j t : X → ℕ}
    (hm : Primrec m) (hL : Primrec L) (hT : Primrec T) (hj : Primrec j) (ht : Primrec t) :
    Primrec fun x => commonIdx (m x) (L x) (T x) (j x) (t x) := by
  unfold commonIdx
  (repeat' first | assumption | exact Primrec.const _ | apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp | apply primrec_toNat)

theorem primrec_prepareIdx {m L T v t : X → ℕ} {s : X → Bool}
    (hm : Primrec m) (hL : Primrec L) (hT : Primrec T) (hs : Primrec s) (hv : Primrec v) (ht : Primrec t) :
    Primrec fun x => prepareIdx (m x) (L x) (T x) (s x) (v x) (t x) := by
  unfold prepareIdx
  (repeat' first | assumption | exact Primrec.const _ | apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp | apply primrec_toNat)

theorem primrec_localIdx {m L T j v t : X → ℕ} {s : X → Bool}
    (hm : Primrec m) (hL : Primrec L) (hT : Primrec T) (hs : Primrec s) (hj : Primrec j)
    (hv : Primrec v) (ht : Primrec t) :
    Primrec fun x => localIdx (m x) (L x) (T x) (s x) (j x) (v x) (t x) := by
  unfold localIdx
  (repeat' first | assumption | exact Primrec.const _ | apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp | apply primrec_toNat)

theorem primrec_maskIdx {L T t v : X → ℕ} {s : X → Bool}
    (hL : Primrec L) (hT : Primrec T) (hs : Primrec s) (ht : Primrec t) (hv : Primrec v) :
    Primrec fun x => maskIdx (L x) (T x) (s x) (t x) (v x) := by
  unfold maskIdx
  (repeat' first | assumption | exact Primrec.const _ | apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp | apply primrec_toNat)

theorem primrec_chart {A : X → List Word} {i : X → ℕ} (hA : Primrec A) (hi : Primrec i) :
    Primrec fun x => chart (A x) (i x) := (Primrec.list_getD []).comp hA hi

theorem primrec_mask {bits : X → List Bool} {L T t v : X → ℕ} {s : X → Bool}
    (hbits : Primrec bits) (hL : Primrec L) (hT : Primrec T) (hs : Primrec s) (ht : Primrec t)
    (hv : Primrec v) : Primrec fun x => mask (bits x) (L x) (T x) (s x) (t x) (v x) :=
  (Primrec.list_getD false).comp hbits (primrec_maskIdx hL hT hs ht hv)

theorem primrec_allN {k : X → ℕ} {f : X → ℕ → Bool} (hk : Primrec k)
    (hf : Primrec fun z : X × ℕ => f z.1 z.2) : Primrec fun x => allN (k x) (f x) :=
  Opcode.primrec_range_all hk hf

theorem primrec_sides {f : X → Bool → Bool} (hf : Primrec fun x => f x false)
    (ht : Primrec fun x => f x true) : Primrec fun x => sides (f x) := Primrec.and.comp hf ht

theorem primrec_pivot {i : X → ℕ} (hi : Primrec i) : Primrec fun x => pivot (i x) :=
  (Primrec.const 2).pair (((Primrec.const false).pair hi).pair
    (((Primrec.const true).pair hi).pair (Primrec.const (false,0,1))))

theorem primrec_shape {b a m limit i : X → ℕ} {A : X → List Word}
    (hb : Primrec b) (ha : Primrec a) (hm : Primrec m) (hA : Primrec A) (hc : Primrec limit)
    (hi : Primrec i) : Primrec fun x => shape (b x) (a x) (m x) (A x) (limit x) (i x) := by
  have h := primrec_chart hA hi
  exact Primrec.and.comp (primrec_admissible hb (Primrec.nat_add.comp (Primrec.nat_add.comp ha hm) ha) h)
    (Primrec.nat_le.comp (primrec_price.comp h) hc).decide

theorem primrec_edge {a m L T j v t : X → ℕ} {A : X → List Word} {s : X → Bool}
    (ha : Primrec a) (hm : Primrec m) (hL : Primrec L) (hT : Primrec T) (hA : Primrec A)
    (hs : Primrec s) (hj : Primrec j) (hv : Primrec v) (ht : Primrec t) :
    Primrec fun x => edge (a x) (m x) (L x) (T x) (A x) (s x) (j x) (v x) (t x) := by
  unfold edge
  apply primrec_equal (Primrec.nat_add.comp (Primrec.nat_add.comp ha hm) ha)
  · exact Primrec.list_append.comp (Primrec.list_append.comp
      (primrec_chart hA (primrec_prepareIdx hm hL hT hs hv ht))
      (primrec_chart hA (primrec_localIdx hm hL hT hs hj hv ht)))
      (primrec_chart hA (primrec_commonIdx hm hL hT hj ht))
  · exact primrec_chart hA (primrec_labelIdx hm hL hs hj hv)

theorem primrec_diag {a m L j v : X → ℕ} {A : X → List Word}
    (ha : Primrec a) (hm : Primrec m) (hL : Primrec L) (hA : Primrec A) (hj : Primrec j)
    (hv : Primrec v) : Primrec fun x => diag (a x) (m x) (L x) (A x) (j x) (v x) := by
  unfold diag
  apply primrec_equal (Primrec.nat_add.comp (Primrec.nat_add.comp ha hm) ha)
  · exact Primrec.list_cons.comp (primrec_pivot (Primrec.nat_add.comp ha hj))
      (primrec_chart hA (primrec_labelIdx hm hL (Primrec.const true) hj hv))
  · exact primrec_chart hA (primrec_labelIdx hm hL (Primrec.const false) hj hv)

theorem primrec_prev {Y Z : Type} [Primcodable Y] [Primcodable Z] {f : X → Z}
    (hf : Primrec f) : Primrec fun z : X × Y => f z.1 := hf.comp Primrec.fst

theorem lift₂ {Z : Type} [Primcodable Z] {f : X → Z} (hf : Primrec f) :
    Primrec fun z : (X × ℕ) × ℕ => f z.1.1 := primrec_prev (primrec_prev hf)

theorem lift₃ {Z : Type} [Primcodable Z] {f : X → Z} (hf : Primrec f) :
    Primrec fun z : ((X × ℕ) × ℕ) × ℕ => f z.1.1.1 := primrec_prev (lift₂ hf)

/-- Uniform in all five dimensions, every incidence, and all stored chart instructions. -/
theorem primrec_valid {b a m L T : X → ℕ} {bits : X → List Bool} {A : X → List Word}
    (hb : Primrec b) (ha : Primrec a) (hm : Primrec m) (hL : Primrec L) (hT : Primrec T)
    (hbits : Primrec bits) (hA : Primrec A) :
    Primrec fun x => valid (b x) (a x) (m x) (L x) (T x) (bits x) (A x) := by
  have limit : Primrec fun x => 54*(a x+2) :=
    Primrec.nat_mul.comp (.const 54) (Primrec.nat_add.comp ha (.const 2))
  have labels (s : Bool) : Primrec fun x => allN (m x) fun j => allN (L x) fun v =>
      shape (b x) (a x) (m x) (A x) (54*(a x+2)) (labelIdx (m x) (L x) s j v) := by
    apply primrec_allN hm
    apply primrec_allN (primrec_prev hL)
    exact primrec_shape (lift₂ hb) (lift₂ ha) (lift₂ hm) (lift₂ hA) (lift₂ limit)
      (primrec_labelIdx (lift₂ hm) (lift₂ hL) (.const s) (primrec_prev .snd) .snd)
  have common : Primrec fun x => allN (m x) fun j => allN (T x) fun t =>
      shape (b x) (a x) (m x) (A x) (54*(a x+2)) (commonIdx (m x) (L x) (T x) j t) := by
    apply primrec_allN hm
    apply primrec_allN (primrec_prev hT)
    exact primrec_shape (lift₂ hb) (lift₂ ha) (lift₂ hm) (lift₂ hA) (lift₂ limit)
      (primrec_commonIdx (lift₂ hm) (lift₂ hL) (lift₂ hT) (primrec_prev .snd) .snd)
  have prepare (s : Bool) : Primrec fun x => allN (L x) fun v => allN (T x) fun t =>
      !mask (bits x) (L x) (T x) s t v ||
        shape (b x) (a x) (m x) (A x) (54*(a x+2)) (prepareIdx (m x) (L x) (T x) s v t) := by
    apply primrec_allN hL
    apply primrec_allN (primrec_prev hT)
    apply Primrec.or.comp
    · exact Primrec.not.comp (primrec_mask (lift₂ hbits) (lift₂ hL) (lift₂ hT) (.const s) .snd (primrec_prev .snd))
    · exact primrec_shape (lift₂ hb) (lift₂ ha) (lift₂ hm) (lift₂ hA) (lift₂ limit)
        (primrec_prepareIdx (lift₂ hm) (lift₂ hL) (lift₂ hT) (.const s) (primrec_prev .snd) .snd)
  have localMaps (s : Bool) : Primrec fun x => allN (m x) fun j => allN (L x) fun v => allN (T x) fun t =>
      !mask (bits x) (L x) (T x) s t v ||
        (shape (b x) (a x) (m x) (A x) 0 (localIdx (m x) (L x) (T x) s j v t) &&
          edge (a x) (m x) (L x) (T x) (A x) s j v t) := by
    apply primrec_allN hm
    apply primrec_allN (primrec_prev hL)
    apply primrec_allN (primrec_prev (primrec_prev hT))
    apply Primrec.or.comp
    · exact Primrec.not.comp (primrec_mask (lift₃ hbits) (lift₃ hL) (lift₃ hT) (.const s) .snd (primrec_prev .snd))
    · apply Primrec.and.comp
      · exact primrec_shape (lift₃ hb) (lift₃ ha) (lift₃ hm) (lift₃ hA) (.const 0)
          (primrec_localIdx (lift₃ hm) (lift₃ hL) (lift₃ hT) (.const s) (lift₂ .snd) (primrec_prev .snd) .snd)
      · exact primrec_edge (lift₃ ha) (lift₃ hm) (lift₃ hL) (lift₃ hT) (lift₃ hA) (.const s)
          (lift₂ .snd) (primrec_prev .snd) .snd
  have diagonal : Primrec fun x => allN (m x) fun j => allN (L x) fun v =>
      diag (a x) (m x) (L x) (A x) j v := by
    apply primrec_allN hm
    apply primrec_allN (primrec_prev hL)
    exact primrec_diag (lift₂ ha) (lift₂ hm) (lift₂ hL) (lift₂ hA) (primrec_prev .snd) .snd
  unfold valid
  repeat' first | exact common | exact diagonal | exact primrec_sides (labels false) (labels true)
                | exact primrec_sides (prepare false) (prepare true)
                | exact primrec_sides (localMaps false) (localMaps true) | apply Primrec.and.comp

end FlatAtlas

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeMinorVerifier
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking the proposed rank without computing an abstract module rank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.MinorROM

open Matrix

variable {L K : Type} [Fintype L] [Field K] {h : ℕ}

/-- Finite data for a rank factorization: a row and column selection and a
candidate inverse for the selected minor. -/
structure Code (L K : Type) (h : ℕ) where
  row : Fin h → L
  col : Fin h → L
  middle : Matrix (Fin h) (Fin h) K

noncomputable def valid [DecidableEq L] [DecidableEq K] (A : Matrix L L K) (c : Code L K h) : Bool :=
  decide ((∀ i j, c.row i = c.row j → i = j) ∧ (∀ i j, c.col i = c.col j → i = j) ∧
    A.submatrix c.row c.col * c.middle = 1 ∧
    A.submatrix id c.col * c.middle * A.submatrix c.row id = A)

theorem valid_iff [DecidableEq L] [DecidableEq K] (A : Matrix L L K) (c : Code L K h) :
    valid A c = true ↔ Function.Injective c.row ∧ Function.Injective c.col ∧
      A.submatrix c.row c.col * c.middle = 1 ∧
      A.submatrix id c.col * c.middle * A.submatrix c.row id = A := by
  rw [valid,decide_eq_true_iff]
  rfl

/-- The finite arithmetic test accepts a certificate at the exact abstract rank. -/
theorem complete [DecidableEq L] [DecidableEq K] (A : Matrix L L K) :
    ∃ c : Code L K A.rank, valid A c = true := by
  obtain ⟨I,J,hi,hj,iu,hf⟩ := exists_skeleton A
  refine ⟨⟨I,J,(A.submatrix I J)⁻¹⟩,(valid_iff _ _).mpr ⟨hi,hj,?_,hf⟩⟩
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp iu)

end Interchange.MinorROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPRMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive-recursive natural-number representatives of modular matrices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Raw

open Matrix

noncomputable abbrev Mat := ℕ → ℕ → ℕ

noncomputable def read (cols : ℕ) (t : List ℕ) : Mat := fun r c => t.getD (r*cols+c) 0

noncomputable def write (rows cols : ℕ) (f : Mat) : List ℕ :=
  (List.range (rows*cols)).map fun k => f (k/cols) (k%cols)

@[simp] theorem read_write {rows cols r c : ℕ} (f : Mat) (hr : r < rows) (hc : c < cols) :
    read cols (write rows cols f) r c = f r c := by
  have hn : r*cols+c < rows*cols := calc
    _ < (r+1)*cols := by simpa only [Nat.succ_mul] using Nat.add_lt_add_left hc (r*cols)
    _ ≤ _ := Nat.mul_le_mul_right cols hr
  rw [read, List.getD_eq_getElem _ _ (by simpa [write] using hn)]
  simp [write, Nat.mod_eq_of_lt hc]
  rw [Nat.mul_comm r cols, Nat.mul_add_div (by omega : 0 < cols), Nat.div_eq_of_lt hc, Nat.add_zero]

noncomputable def add (f g : Mat) : Mat := fun i j => f i j + g i j
noncomputable def neg (p : ℕ) (f : Mat) : Mat := fun i j => p+1 - f i j % (p+1)
noncomputable def sub (p : ℕ) (f g : Mat) : Mat := add f (neg p g)
noncomputable def scale (a : ℕ) (f : Mat) : Mat := fun i j => a * f i j
noncomputable def ident : Mat := fun i j => if i = j then 1 else 0
noncomputable def mult (n : ℕ) (f g : Mat) : Mat := fun i j => ∑ k ∈ Finset.range n, f i k * g k j
noncomputable def powers (n : ℕ) (f : Mat) : ℕ → List ℕ
  | 0 => write n n ident
  | k+1 => write n n (mult n f (read n (powers n f k)))
noncomputable def power (n : ℕ) (f : Mat) (o : ℕ) : Mat := read n (powers n f o)

/-- Interpretation of the in-range entries. -/
noncomputable def interpret (p : ℕ) (a b : ℕ) (f : Mat) : Matrix (Fin a) (Fin b) (ZMod (p+1)) :=
  fun i j => (f i j : ZMod (p+1))

@[simp] theorem interpret_add (p a b : ℕ) (f g : Mat) :
    interpret p a b (add f g) = interpret p a b f + interpret p a b g := by
  ext i j; simp [interpret, add]

@[simp] theorem interpret_neg (p a b : ℕ) (f : Mat) :
    interpret p a b (neg p f) = -interpret p a b f := by
  ext i j
  have h := (Nat.mod_lt (f i j) (Nat.succ_pos p)).le
  simp [interpret, neg, Nat.cast_sub h, ZMod.natCast_mod]

@[simp] theorem interpret_sub (p a b : ℕ) (f g : Mat) :
    interpret p a b (sub p f g) = interpret p a b f - interpret p a b g := by
  rw [sub, interpret_add, interpret_neg, sub_eq_add_neg]

@[simp] theorem interpret_scale (p a b s : ℕ) (f : Mat) :
    interpret p a b (scale s f) = (s : ZMod (p+1)) • interpret p a b f := by
  ext i j; simp [interpret, scale]

@[simp] theorem interpret_ident (p n : ℕ) : interpret p n n ident = 1 := by
  ext i j; by_cases h : i = j <;> simp [interpret, ident, Matrix.one_apply, h, Fin.val_eq_val]

@[simp] theorem interpret_mult (p a b n : ℕ) (f g : Mat) :
    interpret p a b (mult n f g) = interpret p a n f * interpret p n b g := by
  ext i j
  simp only [interpret, mult, Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range (fun k => (f i k : ZMod (p+1)) * (g k j : ZMod (p+1))) n).symm

@[simp] theorem interpret_power (p n : ℕ) (f : Mat) (o : ℕ) :
    interpret p n n (power n f o) = (interpret p n n f) ^ o := by
  induction o with
  | zero =>
    rw [pow_zero, ← interpret_ident p n]
    ext i j; simp [interpret, power, powers, i.isLt, j.isLt]
  | succ o ih =>
    rw [pow_succ', ← ih, ← interpret_mult]
    ext i j; simp [interpret, power, powers, i.isLt, j.isLt]

variable {X Y : Type*} [Primcodable X] [Primcodable Y]

/-- Joint primitive recursiveness in the parameters and both coordinates. -/
noncomputable def EntryPR (f : X → Mat) : Prop := Primrec fun a : X × ℕ × ℕ => f a.1 a.2.1 a.2.2

theorem EntryPR.eval {f : X → Mat} (h : EntryPR f) {x : Y → X} {i j : Y → ℕ}
    (hx : Primrec x) (hi : Primrec i) (hj : Primrec j) : Primrec fun y => f (x y) (i y) (j y) :=
  Primrec.comp h (hx.pair (hi.pair hj))

theorem EntryPR.pull {f : X → Mat} (h : EntryPR f) {u : Y → X} (hu : Primrec u) :
    EntryPR fun y => f (u y) :=
  h.eval (hu.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)

theorem primrec_read {n : X → ℕ} {v : X → List ℕ} (hn : Primrec n) (hv : Primrec v) :
    EntryPR fun x => read (n x) (v x) :=
  (Primrec.list_getD 0).comp (hv.comp .fst) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp .snd) (hn.comp .fst)) (Primrec.snd.comp .snd))

theorem primrec_write {r c : X → ℕ} {f : X → Mat} (hr : Primrec r) (hc : Primrec c) (hf : EntryPR f) :
    Primrec fun x => write (r x) (c x) (f x) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hr hc))
    (hf.eval .fst (Primrec.nat_div.comp .snd (hc.comp .fst)) (Primrec.nat_mod.comp .snd (hc.comp .fst))).to₂

theorem EntryPR.add {f g : X → Mat} (hf : EntryPR f) (hg : EntryPR g) : EntryPR fun x => add (f x) (g x) :=
  Primrec.nat_add.comp hf hg

theorem EntryPR.neg {p : X → ℕ} {f : X → Mat} (hp : Primrec p) (hf : EntryPR f) :
    EntryPR fun x => neg (p x) (f x) :=
  let q := Primrec.succ.comp (hp.comp (Primrec.fst (α := X) (β := ℕ × ℕ)))
  Primrec.nat_sub.comp q (Primrec.nat_mod.comp hf q)

theorem EntryPR.sub {p : X → ℕ} {f g : X → Mat} (hp : Primrec p) (hf : EntryPR f) (hg : EntryPR g) :
    EntryPR fun x => sub (p x) (f x) (g x) := hf.add (EntryPR.neg hp hg)

theorem EntryPR.scale {a : X → ℕ} {f : X → Mat} (ha : Primrec a) (hf : EntryPR f) :
    EntryPR fun x => scale (a x) (f x) := Primrec.nat_mul.comp (ha.comp .fst) hf

theorem primrec_ident : EntryPR (fun _ : X => ident) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)) (.const 1) (.const 0)

/-- Primitive recursive bounded universal quantification over a numerical range. -/
theorem bounded {n : X → ℕ} {P : X → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred (fun t : X × ℕ => P t.1 t.2)) : PrimrecPred (fun x => ∀ k < n x, P x k) := by
  have rel : PrimrecRel (fun k x => P x k) := (hp.comp (Primrec.snd.pair Primrec.fst)).primrecRel
  exact (rel.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

noncomputable def equalMod (p rows cols : ℕ) (A B : Mat) : Prop :=
  ∀ i < rows, ∀ j < cols, A i j % (p+1) = B i j % (p+1)

noncomputable instance instDecidableEqualMod (p rows cols : ℕ) (A B : Mat) : Decidable (equalMod p rows cols A B) :=
  inferInstanceAs (Decidable (∀ i < rows, ∀ j < cols, A i j % (p+1) = B i j % (p+1)))

theorem matches_iff (p rows cols : ℕ) (A B : Mat) :
    equalMod p rows cols A B ↔ interpret p rows cols A = interpret p rows cols B := by
  constructor
  · intro h
    ext i j
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h i i.isLt j j.isLt)
  · intro h i hi j hj
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      (congrFun (congrFun h (⟨i, hi⟩ : Fin rows)) (⟨j, hj⟩ : Fin cols))

theorem primrec_matches {p rows cols : X → ℕ} {A B : X → Mat} (hp : Primrec p) (hr : Primrec rows)
    (hc : Primrec cols) (hA : EntryPR A) (hB : EntryPR B) :
    PrimrecPred fun x => equalMod (p x) (rows x) (cols x) (A x) (B x) := by
  apply bounded hr
  apply bounded (hc.comp .fst)
  let hs := Primrec.succ.comp (hp.comp (Primrec.fst.comp (Primrec.fst (α := X × ℕ) (β := ℕ))))
  exact Primrec.eq.comp (Primrec.nat_mod.comp (hA.eval (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd) hs)
    (Primrec.nat_mod.comp (hB.eval (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd) hs)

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

noncomputable abbrev Picks := List ℕ
noncomputable def index (s : Picks) (i : ℕ) := s.getD i 0
noncomputable def entries (A : Mat) (u v : ℕ → ℕ) : Mat := fun i j => A (u i) (v j)
noncomputable def picks (l h : ℕ) (s : Picks) : Prop :=
  (∀ i < h, index s i < l) ∧ ∀ i < h, ∀ j < h, index s i = index s j → i=j
noncomputable instance instDecidablePicks (l h : ℕ) (s : Picks) : Decidable (picks l h s) :=
  inferInstanceAs (Decidable ((_ ∧ _) : Prop))

noncomputable def laws (p l h : ℕ) (A M : Mat) (s t : Picks) : Prop :=
  picks l h s ∧ picks l h t ∧
  equalMod p h h (mult h (entries A (index s) (index t)) M) ident ∧
  equalMod p l l (mult h (mult h (entries A id (index t)) M) (entries A (index s) id)) A

noncomputable instance instDecidableLaws (p l h : ℕ) (A M : Mat) (s t : Picks) : Decidable (laws p l h A M s t) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _ ∧ _) : Prop))

variable {X : Type*} [Primcodable X]

theorem primrec_index {s : X → Picks} {i : X → ℕ} (hs : Primrec s) (hi : Primrec i) :
    Primrec fun x => index (s x) (i x) :=
  (Primrec.list_getD 0).comp hs hi

theorem primrec_picks {l h : X → ℕ} {s : X → Picks} (hl : Primrec l) (hh : Primrec h)
    (hs : Primrec s) : PrimrecPred fun x => picks (l x) (h x) (s x) := by
  apply PrimrecPred.and
  · exact bounded hh (Primrec.nat_lt.comp (primrec_index (hs.comp .fst) .snd) (hl.comp .fst))
  · apply bounded hh
    apply bounded (hh.comp .fst)
    let P := Primrec.snd.comp (Primrec.fst (α:=X×ℕ) (β:=ℕ))
    let L := (hs.comp (Primrec.fst.comp (Primrec.fst (α:=X×ℕ) (β:=ℕ))))
    exact ((Primrec.eq.comp (primrec_index L P) (primrec_index L .snd)).not.or
      (Primrec.eq.comp P .snd)).of_eq fun _ => by tauto


theorem primrec_entries {A : X → Mat} {u v : X → ℕ → ℕ} (ha : EntryPR A)
    (hu : Primrec₂ u) (hv : Primrec₂ v) : EntryPR fun x => entries (A x) (u x) (v x) :=
  ha.eval .fst (hu.comp .fst (Primrec.fst.comp .snd)) (hv.comp .fst (Primrec.snd.comp .snd))

noncomputable def encode {l h : ℕ} (s : Fin h → Fin l) : Picks := List.ofFn fun i => (s i).val

@[simp] theorem index_encode {l h : ℕ} (s : Fin h → Fin l) (i : Fin h) : index (encode s) i = s i := by
  unfold index encode
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem picks_encode {l h : ℕ} (s : Fin h → Fin l) : picks l h (encode s) ↔ Function.Injective s := by
  constructor
  · intro h x y e
    exact Fin.ext (h.2 x x.isLt y y.isLt (by simpa using congrArg Fin.val e))
  · intro inj
    constructor
    · intro i hi; exact (index_encode s ⟨i,hi⟩).trans_lt (s ⟨i,hi⟩).isLt
    · intro i hi j hj e
      exact congrArg Fin.val (inj (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) (Fin.ext <| (index_encode s ⟨i,hi⟩).symm.trans
        (e.trans (index_encode s ⟨j,hj⟩))))

noncomputable def selected {l h : ℕ} (s : Picks) (hs : picks l h s) (i : Fin h) : Fin l :=
  ⟨index s i,hs.1 i i.isLt⟩

theorem laws_iff {p l h : ℕ} [Fact (p+1).Prime] (A M : Mat) (s t : Picks)
    (hs : picks l h s) (ht : picks l h t) :
    laws p l h A M s t ↔ MinorROM.valid (interpret p l l A)
      ⟨selected s hs,selected t ht,interpret p h h M⟩ = true := by
  have hinj {u : Picks} (hu : picks l h u) : Function.Injective (selected u hu) := fun i j eq =>
    Fin.ext (hu.2 i i.isLt j j.isLt (congrArg Fin.val eq))
  rw [MinorROM.valid_iff]
  simp only [laws,hs,ht,true_and,hinj,matches_iff,interpret_mult,interpret_ident]
  rfl

end Interchange.NumericMinor

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking a finite interchange repair table

All coefficients live in the ground ring. One matrix identity per sign pattern
checks the pencil, both check-row mixers, and the four blocks of the spectral
correction. Each matrix entry is the response to a single input basis column.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair

open Matrix NearSquareRoot.SwapSpectrum

structure Spec (R I J : Type) (m : ℕ) where
  base : Matrix I I R
  term : Fin m → Matrix I I R
  extract : Matrix J I R
  restore : Matrix I J R
  correct : (Fin m → Bool) → Bool → Bool → Matrix J J R

noncomputable def charSign {R : Type} [Ring R] (b : Bool) : R := if b then -1 else 1

noncomputable def signProduct {R : Type} [CommRing R] {m : ℕ} (η : Fin m → Bool) : R :=
  ∏ j, charSign (η j)

variable {R I J : Type} {m : ℕ} [CommRing R]
variable [Fintype I] [DecidableEq I] [Fintype J]

noncomputable def onSign (t : Spec R I J m) (η : Fin m → Bool) : Matrix I I R :=
  t.base + ∑ j, (charSign (η j) : R) • t.term j

noncomputable def response (t : Spec R I J m) (η : Fin m → Bool) (order : ℕ) (half : R) : Matrix I I R :=
  let P := (onSign t η)^order
  let H := t.extract
  let G := t.restore
  let A := t.correct η false false * (H*P) + t.correct η false true * H
  let B := t.correct η true false * (H*P) + t.correct η true true * H
  P - half • (P*(P*P)-P) - P*(G*A) + G*B

/-- The actual Boolean checker used for finite table search. -/
noncomputable def accepts [DecidableEq R] (t : Spec R I J m) (order : ℕ) (half : R) : Bool :=
  @decide (∀ (η : Fin m → Bool) (i j : I), response t η order half i j =
    signProduct η * (1 : Matrix I I R) i j) (by
      refine @Fintype.decidableForallFintype _ _ (fun η => ?_) inferInstance
      refine @Fintype.decidableForallFintype _ _ (fun i => ?_) inferInstance
      refine @Fintype.decidableForallFintype _ _ (fun j => ?_) inferInstance
      infer_instance)

@[simp] theorem accepts_iff [DecidableEq R] (t : Spec R I J m) (order : ℕ) (half : R) :
    accepts t order half = true ↔ ∀ η, response t η order half = (signProduct η : R) • (1 : Matrix I I R) := by
  simp only [accepts, decide_eq_true_eq]
  constructor
  · intro h η
    ext i j
    exact h η i j
  · intro h η i j
    exact congrFun (congrFun (h η) i) j

noncomputable def runSign (t : Spec R I J m) (η : Fin m → Bool) (order : ℕ) (half : R) (x : I → R) : I → R :=
  let P := (onSign t η)^order
  let px := P *ᵥ x
  let a := t.extract *ᵥ px
  let b := t.extract *ᵥ x
  let h := t.correct η false false *ᵥ a + t.correct η false true *ᵥ b
  let k := t.correct η true false *ᵥ a + t.correct η true true *ᵥ b
  px - half • (P *ᵥ (P *ᵥ px) - px) - P *ᵥ (t.restore *ᵥ h) + t.restore *ᵥ k

theorem response_mulVec (t : Spec R I J m) (η : Fin m → Bool) (order : ℕ) (half : R) (x : I → R) :
    response t η order half *ᵥ x = runSign t η order half x := by
  simp only [response, runSign, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec]

/-- The entry tests are necessary and sufficient for every simultaneous input row. -/
theorem accepts_iff_rows [DecidableEq R] (t : Spec R I J m) (order : ℕ) (half : R) :
    accepts t order half = true ↔ ∀ η x, runSign t η order half x = (signProduct η : R) • x := by
  rw [accepts_iff]
  constructor
  · intro h η x
    rw [← response_mulVec,h,smul_mulVec,one_mulVec]
  · intro h η
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [response_mulVec,h,smul_mulVec,one_mulVec]

end InterchangeROMRepair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPRDecode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Row-major ground repair tables and little-endian sign masks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Raw

noncomputable abbrev Tape := List (List ℕ)

noncomputable def atSlot (t : Tape) (u cols : ℕ) : Mat := read cols (t.getD u [])

theorem primrec_atSlot {X : Type*} [Primcodable X] {t : X → Tape} {u cols : X → ℕ}
    (ht : Primrec t) (hu : Primrec u) (hc : Primrec cols) :
    EntryPR fun x => atSlot (t x) (u x) (cols x) :=
  primrec_read hc ((Primrec.list_getD []).comp ht hu)

noncomputable def mask {m : ℕ} : (Fin m → Bool) ≃ Fin (2^m) :=
  (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv

theorem mask_surjective (m : ℕ) : Function.Surjective (mask (m := m)) := mask.surjective

noncomputable def decode (p w s m : ℕ) (t : Tape) : Spec (ZMod (p+1)) (Fin w) (Fin s) m where
  base := interpret p w w (atSlot t 0 w)
  term j := interpret p w w (atSlot t (1+j.val) w)
  extract := interpret p s w (atSlot t (1+m) w)
  restore := interpret p w s (atSlot t (2+m) s)
  correct η out input := interpret p s s (atSlot t
    (3+m+4*(mask η).val+2*out.toNat+input.toNat) s)

noncomputable def matrixTape {p a b : ℕ} (M : Matrix (Fin a) (Fin b) (ZMod (p+1))) : List ℕ :=
  write a b fun i j => if hi : i < a then if hj : j < b then (M ⟨i,hi⟩ ⟨j,hj⟩).val else 0 else 0

@[simp] theorem interpret_matrixTape {p a b : ℕ} (M : Matrix (Fin a) (Fin b) (ZMod (p+1))) :
    interpret p a b (read b (matrixTape M)) = M := by
  ext i j
  simp [interpret,matrixTape,read_write _ i.isLt j.isLt]

/-- The contents of each matrix slot in the serialized table. -/
noncomputable def slot {p w s m : ℕ} (t : Spec (ZMod (p+1)) (Fin w) (Fin s) m) (u : ℕ) : List ℕ :=
  if u = 0 then matrixTape t.base
  else if h : u-1 < m then matrixTape (t.term ⟨u-1,h⟩)
  else if u = 1+m then matrixTape t.extract
  else if u = 2+m then matrixTape t.restore
  else
    let n := u-(3+m)
    if h : n/4 < 2^m then
      matrixTape (t.correct (mask.symm ⟨n/4,h⟩) (decide (2 ≤ n%4)) (decide (n%2 = 1)))
    else []

noncomputable def encode {p w s m : ℕ} (t : Spec (ZMod (p+1)) (Fin w) (Fin s) m) : Tape :=
  (List.range (3+m+4*2^m)).map (slot t)

theorem atSlot_encode {p w s m : ℕ} (t : Spec (ZMod (p+1)) (Fin w) (Fin s) m)
    (u cols : ℕ) (h : u < 3 + m + 4*2^m) :
    atSlot (encode t) u cols = read cols (slot t u) := by
  rw [atSlot,List.getD_eq_getElem _ _ (by simpa [encode] using h)]
  simp [encode]

theorem slot_correct {p w s m : ℕ} (t : Spec (ZMod (p+1)) (Fin w) (Fin s) m)
    (η : Fin m → Bool) (o i : Bool) :
    slot t (3+m+4*(mask η).val+2*o.toNat+i.toNat) = matrixTape (t.correct η o i) := by
  let v := 3+m+4*(mask η).val+2*o.toNat+i.toNat
  change slot t v = _
  have ho : o.toNat ≤ 1 := by cases o <;> decide
  have hi : i.toNat ≤ 1 := by cases i <;> decide
  have h0 : v ≠ 0 := by dsimp [v]; omega
  have h1 : ¬ v-1 < m := by dsimp [v]; omega
  have h2 : v ≠ 1+m := by dsimp [v]; omega
  have h3 : v ≠ 2+m := by dsimp [v]; omega
  have div : (v-(3+m))/4 = (mask η).val := by dsimp [v]; omega
  have out : decide (2 ≤ (v-(3+m))%4) = o := by
    cases o <;> cases i <;> simp [v] <;> omega
  have inp : decide ((v-(3+m))%2 = 1) = i := by
    cases o <;> cases i <;> simp [v] <;> omega
  simp [slot,h0,h1,h2,h3,div,out,inp]

@[simp] theorem decode_encode {p w s m : ℕ} (t : Spec (ZMod (p+1)) (Fin w) (Fin s) m) :
    decode p w s m (encode t) = t := by
  obtain ⟨b,f,h,g,k⟩ := t
  rw [decode, Spec.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp (disch := omega) [atSlot_encode,slot]
  · funext j
    have hj := j.isLt
    simp (disch := omega) [atSlot_encode,slot]
  · simp (disch := omega) [atSlot_encode,slot]
  · simp (disch := omega) [atSlot_encode,slot]
  · funext η o i
    have hk := (mask η).isLt
    have ho : o.toNat ≤ 1 := by cases o <;> decide
    have hi : i.toNat ≤ 1 := by cases i <;> decide
    simp (disch := omega) only [atSlot_encode,slot_correct,interpret_matrixTape]

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeMinorPacking
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the selected minor into three finite numerical tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.NumericMinor

open InterchangeROMRepair.Raw


theorem exists_encoding {p l h : ℕ} [Fact (p+1).Prime] (A : Mat) (c : MinorROM.Code (Fin l) (ZMod (p+1)) h)
    (hc : MinorROM.valid (interpret p l l A) c = true) :
    ∃ s t middle : List ℕ, s.length = h ∧ t.length = h ∧ laws p l h A (read h middle) s t := by
  obtain ⟨hi,hj,_,_⟩ := (MinorROM.valid_iff _ _).mp hc
  let s := encode c.row
  let t := encode c.col
  let hs := (picks_encode c.row).mpr hi
  let ht := (picks_encode c.col).mpr hj
  have eqs : selected s hs = c.row := funext fun i => Fin.ext (index_encode _ i)
  have eqt : selected t ht = c.col := funext fun i => Fin.ext (index_encode _ i)
  refine ⟨s,t,matrixTape c.middle,by simp [s,encode],by simp [t,encode],?_⟩
  apply (laws_iff _ _ s t hs ht).mpr
  simpa only [eqs,eqt,interpret_matrixTape] using hc

end Interchange.NumericMinor

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMajorant
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Freezing mixed-word routing prices at template generation time -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code InterchangeAffineMask

/-- Both weighted sums used for a width or a gather have total coefficient
weight bounded by this numerical function of the opcode. -/
noncomputable def coeffWeight (o : Opcode.Op) := 2*(Opcode.numerator o + Opcode.denominator o)+1

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing the positive native field width from a binary packet header

The same polynomial tree program accepts the unary radix and moving width as
input. Its intermediate powers are maintained in binary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits IntegerMultiplication.Carry

/-- Smallest positive native width that contains all binary field values. -/
noncomputable def width (b n : ℕ) := max 1 (Nat.clog b (2^n))

end InterchangeROMBinary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charges of the padded native rectangle in the binary geometry

The two moving axes each expand by at most one factor of the selected
radix. The numerical coefficient absorbs those factors and the unary
encoding of that radix, while the polynomial degree stays uniform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic

/-- The same coefficient suffices for both adapter passes and the native call. -/
noncomputable def coefficient (b D : ℕ) := b^2*((2*b+3)^D+1)

theorem absorb (N N' w H p A B : ℕ) (row : N'≤B*N) (hcost : p≤A*H)
    (one : 0<H) : N'*(w+p+1) ≤ B*(A+1)*(N*(w+H)) := calc
  _ ≤ (B*N)*((A+1)*(w+H)) := by
    apply Nat.mul_le_mul row
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
  _ = _ := by ring

end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloRip
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging halo adapter tasks to the compact binary header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem row_charge {N u v p H C B : ℕ} (hn : 0 < N) (hh : 0 < H)
    (hpad : p ≤ B*H) (hwidth : v ≤ C*(u+p+1)) :
    (N+1)*(v+1)+1 ≤ (2*(C*(B+2)+1)+1)*(N*(u+H)) := by
  have base : 0 < u+H := by omega
  have poly : u+p+1 ≤ (B+2)*(u+H) := by
    have h := Nat.mul_le_mul_left B (show H ≤ u+H by omega)
    rw [Nat.add_mul]
    omega
  have width : v+1 ≤ (C*(B+2)+1)*(u+H) := by
    have z := hwidth.trans (Nat.mul_le_mul_left C poly)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have hprod := Nat.mul_le_mul (show N+1 ≤ 2*N by omega) width
  calc
    _ ≤ 2*N*((C*(B+2)+1)*(u+H)) + N*(u+H) := by
      have := Nat.mul_pos hn base
      omega
    _ = _ := by ring

end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic

theorem select_aux {A V : Type} [DecidableEq A] (a : A) (v : A → List V)
    (l : List A) (nd : l.Nodup) :
    (l.map fun z => if z=a then v z else []).flatten = if a ∈ l then v a else [] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,rest⟩ := List.nodup_cons.mp nd
    by_cases eq : x = a
    · subst x
      simp [ih rest,nx]
    · have ne : a ≠ x := Ne.symm eq
      simp [eq,ne,ih rest]

noncomputable def label {D : ℕ} (p : Fin D × Fin D) := Nat.pair p.1 p.2

theorem label_injective (D : ℕ) : Function.Injective (label (D:=D)) := by
  intro x y h
  obtain ⟨hu,hv⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Fin.ext hu) (Fin.ext hv)

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPR
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

open Matrix

noncomputable def correctionSlot (m z : ℕ) (u v : Bool) := 3+m+4*z+2*u.toNat+v.toNat

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairFinite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (mix_spectral)

variable {R : Type*} [CommRing R] {m : ℕ}

theorem HermiteScalar {E V ν : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    {W s : ℕ} (u : E) (S : V ≃ₗ[E] (ν → E)) (H : Matrix (Fin s) (Fin W) E)
    (p : ν → Fin W → E)
    (T : ν → ((Fin s → E) × (Fin s → E)) →ₗ[E] ((Fin s → E) × (Fin s → E)))
    (P : (Fin W → V) → Fin W → V)
    (hP : ∀ y i ω, S (P y i) ω = p ω i * S (y i) ω) (x : Fin W → V) (i : Fin W) (ω : ν) :
    let v := fun j => S (x j) ω
    let t := T ω (H *ᵥ (p ω * v), H *ᵥ v)
    S (hermiteRepairProgram 2 u P S H T x i) ω =
      (p ω i - u * (p ω i ^ 3 - p ω i)) * v i - p ω i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i := by
  have hiter (n : ℕ) (y : Fin W → V) : S (P^[n] y i) ω = p ω i ^ n * S (y i) ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hP, ih, pow_succ', mul_assoc]
  dsimp only [hermiteRepairProgram]
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mix_spectral, hP, hiter, ordinaryRepairTable, LinearEquiv.apply_symm_apply]
  ring_nf
  rfl

/-- Every binary pattern has a representative with two distinct symbols per pair. -/
noncomputable def binaryAddress (k : Pattern m) : Address (Fin m) (Fin 2) :=
  fun j => if k j = 0 then (0,1) else (1,0)

theorem pattern_binaryAddress (k : Pattern m) : pattern (binaryAddress k) = k := by
  funext j
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h (k j) with hj | hj <;> simp [pattern, binaryAddress, hj]

noncomputable def scaleRows {E ι : Type*} [CommRing E] (d : ι → E) : (ι → E) →ₗ[E] (ι → E) where
  toFun x := d * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := by ext i; simp [mul_left_comm]

end SwapRepair.ROMCheck

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairLower
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def rowEquiv (m : ℕ) : (Pattern m × ClockPos m) ≃ Fin (width m) := rowIndex m

noncomputable def signPattern (η : Fin m → Bool) : Pattern m := fun j => if η j then 1 else 0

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

open OAI.LinearAlgebra.FiniteFourier SwapRepair

noncomputable def sqrtUp (n : ℕ) : ℕ := if n = 0 then 0 else (n-1).sqrt + 1

theorem sqrtUp_eq (n : ℕ) : sqrtUp n = ⌈Real.sqrt (n : ℝ)⌉₊ := by
  cases n with
  | zero => simp [sqrtUp]
  | succ n =>
    simp only [sqrtUp,Nat.succ_ne_zero,ite_false, if_false,Nat.add_one_sub_one]
    symm
    apply Nat.ceil_eq_iff (Nat.succ_ne_zero _ ) |>.2
    rw [Nat.add_one_sub_one,Real.lt_sqrt (by positivity),Real.sqrt_le_left (by positivity)]
    constructor
    · exact_mod_cast Nat.sqrt_mul_sqrt_lt_succ' n
    · exact_mod_cast Nat.succ_le_succ_sqrt' n

noncomputable def windowRadius (m : ℕ) := sqrtUp (2*m*Nat.clog 2 (2*m))
noncomputable def windowDegree (m : ℕ) := 2*windowRadius m + m%2
noncomputable def pencilOrder (m : ℕ) := 2 ^ Nat.clog 2 (max 2 (windowDegree m))
noncomputable def clockDigits (m : ℕ) := (pencilOrder m+1) ^ (m*2)
noncomputable def rows (m : ℕ) := 2^m * (pencilOrder m)^(clockDigits m)
noncomputable def checkRows (m : ℕ) := rows m / (2*m^3)
noncomputable def basisCount (m : ℕ) := 2 ^ (max (Nat.clog 2 (max 2 (windowDegree m))) (Nat.clog 2 (rows m)))

theorem windowRadius_eq (m : ℕ) : windowRadius m = repairWindowRadius 2 m := by
  simp [windowRadius,sqrtUp_eq,repairWindowRadius,repairWindowR]

theorem windowDegree_eq (m : ℕ) : windowDegree m = repairWindowDegree 2 m := by
  rw [windowDegree,windowRadius_eq,repairWindowDegree,repairWindowUpper,repairWindowLower,
    Int.ceil_add_natCast,Int.floor_sub_natCast]
  have mean : repairWindowMean 2 m = (m : ℝ) / 2 := by norm_num [repairWindowMean]
  rw [mean]
  have h₁ : ⌊(m : ℝ) / 2⌋ = ((m/2 : ℕ) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [le_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
    constructor <;> exact_mod_cast (by omega)
  have h₂ : ⌈(m : ℝ) / 2⌉ = (((m+1)/2 : ℕ) : ℤ) := by
    apply Int.ceil_eq_iff.mpr
    rw [lt_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
    constructor
    · have h : ((m+1)/2 : ℕ)*2 < m+2 := by omega
      rw [Int.cast_natCast]
      have hh : ((((m+1)/2 : ℕ) : ℝ))*2 < (m:ℝ)+2 := by exact_mod_cast h
      linarith
    · exact_mod_cast (by omega)
  rw [h₁,h₂]
  omega

theorem pencilOrder_eq (m : ℕ) : pencilOrder m = order m := by
  simp [pencilOrder,windowDegree_eq,order,countPencilOrder]

theorem clockDigits_eq (m : ℕ) : clockDigits m = clock m := by
  simp [clockDigits,pencilOrder_eq,clock,primeClockDigits]

theorem primrec_sqrtUp : Primrec sqrtUp :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_sqrt.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
      (Primrec.const 1))

end InterchangeROMRepair.Sizes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.decode_encode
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

noncomputable def Spec.reindex (t : Spec R I J m) (a : I' ≃ I) (b : J' ≃ J) : Spec R I' J' m where
  base := t.base.submatrix a a
  term j := (t.term j).submatrix a a
  extract := t.extract.submatrix b a
  restore := t.restore.submatrix a b
  correct η o i := (t.correct η o i).submatrix b b

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype J'] in
theorem onSign_reindex (t : Spec R I J m) (a : I' ≃ I) (b : J' ≃ J) (η : Fin m → Bool) :
    onSign (t.reindex a b) η = (onSign t η).submatrix a a := by
  ext i j
  simp [onSign, Spec.reindex, Matrix.sum_apply]

theorem sm_pow (P : Matrix I I R) (a : I' ≃ I) (n : ℕ) :
    P.submatrix a a ^ n = (P^n).submatrix a a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,submatrix_mul_equiv,pow_succ]

theorem sm_add {A B D E : Type} (P Q : Matrix D E R) (a : A → D) (b : B → E) :
    P.submatrix a b + Q.submatrix a b = (P+Q).submatrix a b := rfl

theorem sm_sub {A B D E : Type} (P Q : Matrix D E R) (a : A → D) (b : B → E) :
    P.submatrix a b - Q.submatrix a b = (P-Q).submatrix a b := rfl

theorem sm_scale {A B D E : Type} (s : R) (P : Matrix D E R) (a : A → D) (b : B → E) :
    s • P.submatrix a b = (s • P).submatrix a b := rfl

theorem response_reindex (t : Spec R I J m) (a : I' ≃ I) (b : J' ≃ J)
    (η : Fin m → Bool) (order : ℕ) (half : R) :
    response (t.reindex a b) η order half = (response t η order half).submatrix a a := by
  simp only [response, onSign_reindex, sm_pow]
  simp only [Spec.reindex, submatrix_mul_equiv, sm_add, sm_sub, sm_scale]

theorem accepts_reindex [DecidableEq R] (t : Spec R I J m) (a : I' ≃ I) (b : J' ≃ J)
    (order : ℕ) (half : R) (h : accepts t order half = true) :
    accepts (t.reindex a b) order half = true := by
  rw [accepts_iff] at h ⊢
  intro η
  rw [response_reindex,h,← sm_scale,submatrix_one_equiv]

end InterchangeROMRepair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCharacteristic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective choice of a data characteristic with strict exponent slack -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

/-- Bounded trial division, including the two degenerate nonprime inputs. -/
theorem primrecPrime : PrimrecPred Nat.Prime := by
  have divisor : PrimrecRel fun d n : ℕ => n % d ≠ 0 ∨ d = 1 :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not.or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))).primrecRel
  have check := (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (divisor.forall_lt.comp Primrec.id Primrec.id)
  apply check.of_eq
  intro n
  simp [Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero,Classical.or_iff_not_imp_left]

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairCompiler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def rowCount (m : ℕ) := rows m * basisCount m
noncomputable def checkCount (m : ℕ) := checkRows m * basisCount m
noncomputable def halfCode (p : ℕ) := (p+2)/2

theorem primrec_halfCode : Primrec halfCode :=
  Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.id (.const 2)) (.const 2)

theorem halfCode_spec {p : ℕ} (prime : (p+1).Prime) (odd : 2 < p+1) :
    2 * (halfCode p : ZMod (p+1)) = 1 := by
  have hb := prime.eq_two_or_odd.resolve_left (by omega)
  have h : 2 * halfCode p = (p+1)+1 := by unfold halfCode; omega
  calc
    _ = ((2 * halfCode p : ℕ) : ZMod (p+1)) := by push_cast; rfl
    _ = (((p+1)+1 : ℕ) : ZMod (p+1)) := by rw [h]
    _ = 1 := by rw [Nat.cast_add_one, ZMod.natCast_self,zero_add]

end InterchangeROMRepair.Raw

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous effective tests for the paper's two call-count bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open Filter

noncomputable def midExponent (j : ℕ) : ℝ := 1/2 + 1/(2*((j:ℝ)+2))
noncomputable def targetExponent (j : ℕ) : ℝ := 1/2 + 1/((j:ℝ)+2)

end Generator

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

/-- Independent ground-field records occupied by all labels. -/
noncomputable def width (m L : ℕ) := rows m * basisCount m * L

/-- Recursive call bound on one whole batch, before the radix split. -/
noncomputable def calls (m a L h inc : ℕ) :=
  (4 * pencilOrder m) * (108 * (rows m * basisCount m) * (a+2) * (1+inc) * (L+m*h)) +
    4*m*(checkRows m * basisCount m)*L

open StageRoute StageLedger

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

open InterchangeROMRepair.Raw FlatAtlas StageLedger

noncomputable def flag (bits : List Bool) (l t : ℕ) (s : Bool) (key v : ℕ) : ℕ :=
  if _root_.OAI.Computability.NearSquareRoot.FlatAtlas.mask bits l t s key v then 1 else 0

noncomputable def matrix (bits : List Bool) (l t : ℕ) : Mat :=
  add ident (mult t (fun i j => flag bits l t true j i) (flag bits l t false))

noncomputable def degree (bits : List Bool) (l t : ℕ) (s : Bool) (v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, flag bits l t s i v

variable {X : Type} [Primcodable X]

theorem primrec_flag {bits : X → List Bool} {l t key v : X → ℕ} (s : Bool)
    (hs : Primrec bits) (hl : Primrec l) (ht : Primrec t) (hk : Primrec key) (hv : Primrec v) :
    Primrec fun x => flag (bits x) (l x) (t x) s (key x) (v x) := by
  let idx := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const s.toNat) ht) hk) hl) hv
  have hbit := (Primrec.list_getD false).comp hs idx
  exact Primrec.ite (Primrec.eq.comp hbit (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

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

noncomputable abbrev Data := (List ℕ × List Bool) ×
  (List Opcode.Word × List ℕ × List ℕ × List ℕ × Raw.Tape)

namespace Data

noncomputable def header (x : Data) (i : ℕ) := x.1.1.getD i 0
noncomputable abbrev p (x : Data) := x.header 0
noncomputable abbrev b (x : Data) := x.header 1
noncomputable abbrev m (x : Data) := x.header 2
noncomputable abbrev a (x : Data) := x.header 3
noncomputable abbrev labels (x : Data) := x.header 4
noncomputable abbrev rectangles (x : Data) := x.header 5
noncomputable abbrev rank (x : Data) := x.header 6
noncomputable abbrev inc (x : Data) := x.header 7
noncomputable abbrev mask (x : Data) := x.1.2
noncomputable abbrev chart (x : Data) := x.2.1
noncomputable abbrev row (x : Data) := x.2.2.1
noncomputable abbrev col (x : Data) := x.2.2.2.1
noncomputable abbrev middle (x : Data) := x.2.2.2.2.1
noncomputable abbrev repair (x : Data) := x.2.2.2.2.2
noncomputable abbrev modulusIndex (x : Data) := x.p-1
noncomputable abbrev labelMatrix (x : Data) := TemplateMasks.matrix x.mask x.labels x.rectangles
noncomputable abbrev width (x : Data) := TemplateCost.width x.m x.labels
noncomputable abbrev calls (x : Data) := TemplateCost.calls x.m x.a x.labels x.rank x.inc

noncomputable def sizeChecks (threshold : ℕ) (x : Data) : Prop :=
  x.p.Prime ∧ 2 < x.p ∧ x.b.Prime ∧ threshold < x.b ∧ x.width < x.b ∧
    2 ≤ x.m ∧ 0 < x.labels ∧ x.row.length = x.rank ∧ x.col.length = x.rank

noncomputable def degreeChecks (x : Data) : Prop :=
  (∀ v < x.labels, TemplateMasks.degree x.mask x.labels x.rectangles false v ≤ x.inc) ∧
  (∀ v < x.labels, TemplateMasks.degree x.mask x.labels x.rectangles true v ≤ x.inc)

noncomputable instance instDecidableSizeChecks (threshold : ℕ) (x : Data) : Decidable (sizeChecks threshold x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

noncomputable instance instDecidableDegreeChecks (x : Data) : Decidable (degreeChecks x) :=
  inferInstanceAs (Decidable ((∀ v < x.labels, TemplateMasks.degree x.mask x.labels x.rectangles false v ≤ x.inc) ∧
    (∀ v < x.labels, TemplateMasks.degree x.mask x.labels x.rectangles true v ≤ x.inc)))

theorem primrec_header (i : ℕ) : Primrec fun x : Data => x.header i :=
  (Primrec.list_getD 0).comp (Primrec.fst.comp .fst) (.const i)

theorem primrec_mask : Primrec mask := Primrec.snd.comp .fst
theorem primrec_chart : Primrec chart := Primrec.fst.comp .snd
theorem primrec_row : Primrec row := Primrec.fst.comp (Primrec.snd.comp .snd)
theorem primrec_col : Primrec col := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
theorem primrec_middle : Primrec middle := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
theorem primrec_repair : Primrec repair := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
theorem primrec_modulusIndex : Primrec modulusIndex := Primrec.nat_sub.comp (primrec_header 0) (.const 1)

end Data
end Interchange.Template

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CNumbering the labels and rectangle keys of a finite template

Relabeling replaces each endpoint and chart by the same geometric incidence
in finite ordinal coordinates. It preserves chart words, incidence counts,
rectangle-matrix coefficients, and the factorization supplied by a minor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateGeometry

open StageLedger

variable {L B : Type}
  {l t : ℕ}
  (e : L ≃ Fin l)
  (k : B ≃ Fin t)

variable [DecidableEq L]

noncomputable def ordinal (l t : ℕ) : ((Bool × Fin t) × Fin l) ≃ Fin (2*t*l) :=
  (Equiv.prodCongr ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

theorem ordinal_val (s : Bool) (j : Fin t) (v : Fin l) :
    (ordinal l t ((s,j),v)).val = FlatAtlas.maskIdx l t s j v := by
  change v.val + l * (j.val + t * (finTwoEquiv.symm s).val) = (s.toNat * t + j.val) * l + v.val
  cases s <;> simp [finTwoEquiv] <;> ring

section Minor
variable {K : Type} [Field K] [DecidableEq K] {h : ℕ}

noncomputable def minor (c : MinorROM.Code L K h) : MinorROM.Code (Fin l) K h :=
  ⟨e ∘ c.row, e ∘ c.col, c.middle⟩

theorem valid_minor [Fintype L] (A : Matrix L L K) (c : MinorROM.Code L K h)
    (hc : MinorROM.valid A c = true) :
    MinorROM.valid (A.submatrix e.symm e.symm) (minor e c) = true := by
  obtain ⟨hi,hj,inv,fac⟩ := (MinorROM.valid_iff _ _).mp hc
  refine (MinorROM.valid_iff _ _).mpr ⟨e.injective.comp hi,e.injective.comp hj,?_,?_⟩
  · simpa [minor, Matrix.submatrix_submatrix, Function.comp_def] using inv
  · ext i j
    simpa [minor, Matrix.mul_apply, Matrix.submatrix_apply] using
      congrFun (congrFun fac (e.symm i)) (e.symm j)

end Minor
end Interchange.TemplateGeometry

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

noncomputable def enumerate (n : ℕ) : Data := (Encodable.decode n).getD default

@[simp] theorem enumerate_encode (x : Data) : enumerate (Encodable.encode x) = x := by
  simp [enumerate]

theorem primrec_enumerate : Primrec enumerate := Primrec.option_getD.comp Primrec.decode (.const _)

end Data
end Interchange.Template

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected native interchange codes at every requested exponent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Interchange
  GeneratorSyntax

/-- Exponent index and lower bound on the radix. -/
noncomputable abbrev Index := ℕ × ℕ

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected ground-field repair on a physical interchange layout

The large row bank stays in ground-field coordinates. The correction converts
only its two check blocks into spectral coordinates and converts the two output
blocks back. All four predictors use the same grouped rectangle program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace InterchangeROMRepair.Physical

open Interchange SwapSpectrum Matrix

variable {R L X U V C : Type} [Field R] [Fintype U] [Fintype V] {m : ℕ}

noncomputable abbrev Bank (R L X V : Type) := L → X → V → R

open IntegerMultiplication IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeSlots Support Interchange.StageScript

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageRoles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered register banks of a shared rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage

noncomputable abbrev Role := ℕ × ℕ × ℕ × ℕ

noncomputable def label (v : ℕ) : Role := (0,0,v,0)
noncomputable def endpoint (v b : ℕ) : Role := (1,0,v,b)
noncomputable def queryEndpoint (j v b : ℕ) : Role := (2,j,v,b)
noncomputable def rectangle (j b : ℕ) : Role := (3,j,0,b)
noncomputable def rankTerm (j i k : ℕ) : Role := (4,j,i,k)
noncomputable def rankRow (j i : ℕ) : Role := (5,j,i,0)
noncomputable def queryLabel (j v : ℕ) : Role := (6,j,v,0)

/-- A flat geometric frame. Fields are query count, label count, rectangle count,
the side-major incidence mask, and the selected row and column labels. -/
noncomputable abbrev Frame := ℕ × ℕ × ℕ × List Bool × List ℕ × List ℕ

namespace Frame

noncomputable def queries (g : Frame) := g.1
noncomputable def labels (g : Frame) := g.2.1
noncomputable def boxes (g : Frame) := g.2.2.1
noncomputable def mask (g : Frame) := g.2.2.2.1
noncomputable def minor (g : Frame) (side : Bool) := if side then g.2.2.2.2.1 else g.2.2.2.2.2

noncomputable def incident (g : Frame) (side : Bool) (v b : ℕ) : Bool :=
  (mask g)[(side.toNat*boxes g+b)*labels g+v]?.getD false

noncomputable def localBoxes (g : Frame) (side : Bool) (v : ℕ) : List ℕ :=
  (List.range (boxes g)).filter (incident g side v)

noncomputable def labelsBank (g : Frame) : List Role := (List.range (labels g)).map label

noncomputable def endpoints (g : Frame) (side : Bool) : List Role :=
  (List.range (labels g)).flatMap fun v => (localBoxes g side v).map (endpoint v)

noncomputable def queryEndpoints (g : Frame) (side : Bool) : List Role :=
  (List.range (queries g)).flatMap fun j =>
    (endpoints g side).map fun (_,_,v,b) => queryEndpoint j v b

noncomputable def product (n m : ℕ) (f : ℕ → ℕ → Role) : List Role :=
  (List.range n).flatMap fun j => (List.range m).map (f j)

noncomputable def boxesBank (g : Frame) := product (queries g) (boxes g) rectangle
noncomputable def rankBank (g : Frame) := product (queries g) (minor g true).length rankRow
noncomputable def queryBank (g : Frame) := product (queries g) (labels g) queryLabel

noncomputable def terms (g : Frame) (side : Bool) : List Role :=
  (List.range (queries g)).flatMap fun j =>
    (List.range (minor g side).length).flatMap fun i =>
      let v := (minor g side)[i]?.getD 0
      rankTerm j i 0 :: (localBoxes g side v).map (fun b => rankTerm j i (b+1))

/-- Banks indexed by their position in the stage, including entry and exit. -/
noncomputable def bank (g : Frame) : ℕ → List Role
  | 0 => labelsBank g
  | 1 => labelsBank g ++ endpoints g false
  | 2 => labelsBank g ++ queryEndpoints g false
  | 3 => labelsBank g ++ boxesBank g
  | 4 => labelsBank g ++ boxesBank g ++ terms g true
  | 5 => labelsBank g ++ boxesBank g ++ rankBank g
  | 6 => labelsBank g ++ boxesBank g ++ terms g false
  | 7 => labelsBank g ++ queryBank g ++ boxesBank g
  | 8 => labelsBank g ++ queryBank g ++ queryEndpoints g true
  | 9 | 10 => labelsBank g ++ endpoints g true
  | _ => labelsBank g

noncomputable abbrev Table := ℕ × List Role × List Role

/-- Literal programs contain no geometrically impossible incidence leg. -/
theorem endpoint_mem (g : Frame) (side : Bool) (v b : ℕ) :
    endpoint v b ∈ endpoints g side ↔ v < labels g ∧ b < boxes g ∧ incident g side v b := by
  simp [endpoints,localBoxes,endpoint]

theorem queryEndpoint_mem (g : Frame) (side : Bool) (j v b : ℕ) :
    queryEndpoint j v b ∈ queryEndpoints g side ↔
      j < queries g ∧ v < labels g ∧ b < boxes g ∧ incident g side v b := by
  simp [queryEndpoints,endpoints,localBoxes,queryEndpoint,endpoint]

end Frame
end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerify
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed register sets for the rectangle stage's literal frame -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame
open Interchange Interchange.StageLedger

namespace Realization

variable {g : Frame}

noncomputable def labelCode (v : Fin (labels g)) : Role := label v.val
noncomputable def boxCode (p : Fin (queries g) × Fin (boxes g)) : Role := rectangle p.1 p.2
noncomputable def queryCode (p : Fin (queries g) × Fin (labels g)) : Role := queryLabel p.1 p.2

end Realization
end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageMoves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked source indices and oriented chart slots in each sparse stage route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open Interchange

/-- Word-level inversion used by a reverse chart slot, including the null gather. -/
noncomputable def rewindOp (o : Opcode.Op) : Opcode.Op :=
  match Opcode.tag o with
  | 0 => (0,Opcode.target o,Opcode.source o,Opcode.negative o,Opcode.denominator o,Opcode.numerator o)
  | 1 => if Opcode.numerator o = 0 then o else
    (1,Opcode.target o,Opcode.source o,!Opcode.negative o,Opcode.numerator o,Opcode.denominator o)
  | _ => o

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyImage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact image of each typed rectangle register class -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame
open Interchange Interchange.StageLedger

/-- The literal role list contains exactly the image of the injective register encoding. -/
structure Codec {A : Type} (xs : List Role) (enc : A → Role) : Prop where
  injective : Function.Injective enc
  image : ∀ z, z ∈ xs ↔ ∃ a, enc a = z

namespace Codec
variable {A B : Type} {xs ys : List Role} {enc : A → Role} {dec : B → Role}

theorem mem (c : Codec xs enc) (a : A) : enc a ∈ xs := (c.image _).mpr ⟨a,rfl⟩

theorem append (a : Codec xs enc) (b : Codec ys dec) (nd : (xs++ys).Nodup) :
    Codec (xs++ys) (Sum.elim enc dec) := by
  have dj := nd.disjoint
  constructor
  · rintro (x|y) (x'|y') e
    · exact congrArg Sum.inl (a.injective e)
    · change enc x = dec y' at e
      exact False.elim (dj (a.mem x) (e.symm ▸ b.mem y'))
    · change dec y = enc x' at e
      exact False.elim (dj (a.mem x') (e ▸ b.mem y))
    · exact congrArg Sum.inr (b.injective e)
  · intro z
    rw [List.mem_append,a.image,b.image]
    constructor
    · rintro (⟨u,rfl⟩| ⟨v,rfl⟩)
      · exact ⟨.inl u,rfl⟩
      · exact ⟨.inr v,rfl⟩
    · rintro ⟨(x|y),rfl⟩
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨y,rfl⟩

end Codec

namespace Realization

variable {g : Frame}

theorem label_codec : Codec (labelsBank g) (labelCode (g:=g)) := by
  constructor
  · intro a b e
    exact Fin.ext (congrArg (fun z : Role => z.2.2.1) e)
  · intro z
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact ⟨⟨v,List.mem_range.mp hv⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩

theorem prod_codec (m n : ℕ) (f : ℕ → ℕ → Role) (right : Role → ℕ)
    (h₁ : ∀ j k, (f j k).2.1 = j) (h₂ : ∀ j k, right (f j k) = k) :
    Codec (product m n f) (fun p : Fin m × Fin n => f p.1 p.2) := by
  constructor
  · rintro ⟨j,k⟩ ⟨j',k'⟩ e
    apply Prod.ext <;> apply Fin.ext
    · exact (h₁ j k).symm.trans ((congrArg (fun z : Role => z.2.1) e).trans (h₁ j' k'))
    · exact (h₂ j k).symm.trans ((congrArg right e).trans (h₂ j' k'))
  · intro z
    constructor
    · intro h
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact ⟨(⟨j,List.mem_range.mp hj⟩,⟨k,List.mem_range.mp hk⟩),rfl⟩
    · rintro ⟨⟨j,k⟩,rfl⟩
      exact List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,
        List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩⟩

theorem box_codec : Codec (boxesBank g) (boxCode (g:=g)) :=
  prod_codec _ _ _ (fun z => z.2.2.2) (fun _ _ => rfl) (fun _ _ => rfl)

theorem query_codec : Codec (queryBank g) (queryCode (g:=g)) :=
  prod_codec _ _ _ (fun z => z.2.2.1) (fun _ _ => rfl) (fun _ _ => rfl)

end Realization
end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyNodup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniqueness of the literal rectangle-stage register addresses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame

theorem groups {A B : Type} (xs : List A) (ys : A → List B) (key : B → A)
    (hx : xs.Nodup) (hy : ∀ x, (ys x).Nodup) (hk : ∀ x z, z ∈ ys x → key z = x) :
    (xs.flatMap ys).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => hy x,hx.imp ?_⟩
  intro i j ne z hi hj
  exact ne ((hk i z hi).symm.trans (hk j z hj))

theorem local_nodup (g : Frame) (s : Bool) (v : ℕ) :
    (localBoxes g s v).Nodup := List.nodup_range.filter _

theorem labels_nodup (g : Frame) : (labelsBank g).Nodup :=
  List.nodup_range.map (fun _ _ e => congrArg (fun z : Role => z.2.2.1) e)

theorem endpoints_nodup (g : Frame) (s : Bool) : (endpoints g s).Nodup := by
  apply groups _ _ (fun z => z.2.2.1) List.nodup_range
  · intro v
    exact (local_nodup g s v).map (fun _ _ e => congrArg (fun z : Role => z.2.2.2) e)
  · intro x z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl

theorem query_expanded (g : Frame) (s : Bool) :
    queryEndpoints g s = (List.range (queries g)).flatMap fun j =>
      (List.range (labels g)).flatMap fun v => (localBoxes g s v).map (queryEndpoint j v) := by
  simp [queryEndpoints,endpoints,List.map_flatMap,List.map_map,endpoint,Function.comp_def]

theorem queries_nodup (g : Frame) (s : Bool) : (queryEndpoints g s).Nodup := by
  rw [query_expanded]
  apply groups _ _ (fun z => z.2.1) List.nodup_range
  · intro j
    apply groups _ _ (fun z => z.2.2.1) List.nodup_range
    · intro v
      exact (local_nodup g s v).map (fun _ _ e => congrArg (fun z : Role => z.2.2.2) e)
    · intro x z hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      rfl
  · intro j z hz
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    rfl

theorem product_nodup (m n : ℕ) (make : ℕ → ℕ → Role) (right : Role → ℕ)
    (h₁ : ∀ j k, (make j k).2.1 = j) (h₂ : ∀ j k, right (make j k) = k) :
    (product m n make).Nodup := by
  apply groups _ _ (fun z => z.2.1) List.nodup_range
  · intro j
    exact List.nodup_range.map (fun a b e => (h₂ j a).symm.trans ((congrArg right e).trans (h₂ j b)))
  · intro j z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact h₁ j k

theorem terms_nodup (g : Frame) (s : Bool) : (terms g s).Nodup := by
  apply groups _ _ (fun z => z.2.1) List.nodup_range
  · intro j
    apply groups _ _ (fun z => z.2.2.1) List.nodup_range
    · intro i
      apply List.nodup_cons.mpr
      constructor
      · simp [rankTerm]
      · apply (local_nodup g s _).map
        intro a b e
        exact Nat.succ.inj (congrArg (fun z : Role => z.2.2.2) e)
    · intro i z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
        rfl
  · intro j z hz
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
      rfl

noncomputable def Tags (xs : List Role) (ts : List ℕ) : Prop := ∀ z ∈ xs, z.1 ∈ ts

theorem tags_append {xs ys : List Role} {lx ly : List ℕ}
    (hx : Tags xs lx) (hy : Tags ys ly) : Tags (xs++ys) (lx++ly) := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact List.mem_append_left _ (hx _ h)
  · exact List.mem_append_right _ (hy _ h)

theorem joinNodup {xs ys : List Role} {lx ly : List ℕ} (hx : xs.Nodup) (hy : ys.Nodup)
    (ax : Tags xs lx) (ay : Tags ys ly) (d : lx.Disjoint ly) : (xs++ys).Nodup :=
  hx.append hy (fun z h k => d (ax z h) (ay z k))

theorem has_labels (g : Frame) : Tags (labelsBank g) [0] := by
  rintro z h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp [label]

theorem has_endpoints (g : Frame) (s : Bool) : Tags (endpoints g s) [1] := by
  intro z h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp [endpoint]

theorem has_queries (g : Frame) (s : Bool) : Tags (queryEndpoints g s) [2] := by
  intro z h
  rw [query_expanded] at h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp [queryEndpoint]

theorem has_prod (m n : ℕ) (f : ℕ → ℕ → Role) (t : ℕ) (ht : ∀ x y, (f x y).1 = t) :
    Tags (product m n f) [t] := by
  intro z h
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  simp [ht]

theorem has_terms (g : Frame) (s : Bool) : Tags (terms g s) [4] := by
  intro z h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · simp [rankTerm]
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp [rankTerm]

theorem bank_nodup (g : Frame) (n : ℕ) : (bank g n).Nodup := by
  have lb := labels_nodup g
  have bt : Tags (boxesBank g) [3] := has_prod _ _ _ _ (fun _ _ => rfl)
  have rt : Tags (rankBank g) [5] := has_prod _ _ _ _ (fun _ _ => rfl)
  have qt : Tags (queryBank g) [6] := has_prod _ _ _ _ (fun _ _ => rfl)
  have bs : (boxesBank g).Nodup := product_nodup _ _ _ (fun z => z.2.2.2) (fun _ _ => rfl) (fun _ _ => rfl)
  have rs : (rankBank g).Nodup := product_nodup _ _ _ (fun z => z.2.2.1) (fun _ _ => rfl) (fun _ _ => rfl)
  have qs : (queryBank g).Nodup := product_nodup _ _ _ (fun z => z.2.2.1) (fun _ _ => rfl) (fun _ _ => rfl)
  have base := joinNodup lb bs (has_labels g) bt (by simp [List.Disjoint])
  have spec := joinNodup lb qs (has_labels g) qt (by simp [List.Disjoint])
  have ep (s) := joinNodup lb (endpoints_nodup g s) (has_labels g) (has_endpoints g s) (by simp [List.Disjoint])
  match n with
  | 0 => exact lb
  | 1 => exact ep false
  | 2 => exact joinNodup lb (queries_nodup g false) (has_labels g) (has_queries g false) (by simp [List.Disjoint])
  | 3 => exact base
  | 4 | 6 =>
    exact joinNodup base (terms_nodup g _) (tags_append (has_labels g) bt) (has_terms g _) (by simp [List.Disjoint])
  | 5 => exact joinNodup base rs (tags_append (has_labels g) bt) rt (by simp [List.Disjoint])
  | 7 => exact joinNodup spec bs (tags_append (has_labels g) qt) bt (by simp [List.Disjoint])
  | 8 => exact joinNodup spec (queries_nodup g true) (tags_append (has_labels g) qt) (has_queries g true) (by simp [List.Disjoint])
  | 9 | 10 => exact ep true
  | _+11 => exact lb

end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPayload
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Verified native repair of an arbitrary-width packet using a selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data
open InterchangeROMRepair InterchangeROMRepair.Physical
  StageScript IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip.Dims

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}

noncomputable abbrev Ground (x : Data) := ZMod (x.modulusIndex+1)
noncomputable abbrev WideIndex (x : Data) := Fin (Raw.rowCount x.m)
noncomputable abbrev CheckIndex (x : Data) := Fin (Raw.checkCount x.m)

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMWordPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable coefficient for the whole address word

Each instruction has a frozen numerical weight. The header maintenance
performed by the sequence contributes one additional fixed cost per opcode.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code

/-- A numerical cost computed from the word, outside of the runtime geometry. -/
noncomputable def weight (sum length : ℕ) := sum+110*(length+1)+2

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleForever
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unbounded finite prefixes of a deterministic tape computation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication TM
variable {A Q I : Type}

/-- The rule admits a finite execution of each length from the given tapes. -/
noncomputable def RunsForever (m : Rule A Q I) (x : Config A Q I) : Prop :=
  ∀ t : ℕ, ∃ y, Trace (advance m) x t y

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExpose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exposing the round controller's head position as a unary word

Sweep the cursor left to its origin, writing one true bit per step. Then cross the
word in reverse while restoring the cursor. The blank just left of the word stops
the return sweep, leaving the unary output under its low-end head.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose

open IntegerMultiplication TM

noncomputable def word (n : ℕ) (p : ℤ) : Tape (Option Bool) :=
  ⟨p, fun d => if 0 ≤ p+d ∧ p+d < n then some true else none⟩

@[simp] theorem word_at_zero (n : ℕ) :
    word n 0 = Tape.loaded none ((List.replicate n true).map some) := by
  simp only [word,Tape.loaded,Tape.mk.injEq,true_and,zero_add]
  funext k
  cases k with
  | ofNat i => simp [List.getElem?_replicate]; split <;> simp_all
  | negSucc => simp

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotTracks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a physical transition table with a stationary auxiliary track

A cell's logical symbol is stored alongside address-dependent fence and snapshot
information. A local write updates both components, preserving any immutable
marks at the old address. Extending the rule to more heads costs no transitions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotTracks
open IntegerMultiplication TM
variable {A D Q J : Type}

noncomputable def dataTape {T : Type} (tag : ℤ → T) (t : Tape D) : Tape (T × D) :=
  ⟨t.pos,fun k => (tag (t.pos+k),t.view k)⟩

noncomputable def dataCfg {T : Type} (tag : J → ℤ → T) (x : Config D Q J) : Config (T × D) Q J :=
  ⟨x.pc,fun j => dataTape (tag j) (x.tape j)⟩

end Uniform.SlotTracks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed physical schedule around a restartable candidate executor

The two counter heads of the schedule are exposed to the executor. The executor
can read their offsets by scanning to the origin marks. Its unsuccessful return
must restore these heads and the reusable work tapes. The combined machine delegates
each executor instruction to the same finite tape transition table, then resumes
the geometric enumeration. An accepting return halts the combined rule in place.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine
open IntegerMultiplication
variable {A Q I : Type}

noncomputable abbrev Index (I : Type) := Bool ⊕ I
end ScheduleMachine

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

noncomputable abbrev Bank (I : Type) := Option (I ⊕ Bool)
noncomputable abbrev Axis (I : Type) := ScheduleMachine.Index (Bank I)
end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recode a physical slot by independent tape-alphabet permutations

Different tape banks may use different symbols on their infinite blank tails.
A fixed permutation on each head recodes the local read and write. Keeping the
permutations on the two counters and the designated output equal to the identity
preserves the scheduler interface, including literal publication and exact rollback.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBlank

open IntegerMultiplication TM ScheduleMachine

variable {A Q J : Type}

noncomputable def tape (e : Equiv.Perm A) (x : Tape A) : Tape A := ⟨x.pos,e ∘ x.view⟩

@[simp] theorem tape_refl (x : Tape A) : tape (Equiv.refl A) x = x := rfl

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a published attempt on the scheduler's physical tapes

The two cursor heads remain parked throughout the middle phase. The other
heads run the trial under an immutable tally track, including the published
output at the untagged output port.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLift

open IntegerMultiplication TM SlotLayout

variable {I D Q : Type}

noncomputable def bankPort : Bank I ↪ Axis I := ⟨Sum.inr, Sum.inr_injective⟩

end Uniform.SlotLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One signed fence-installation sweep

The gauge specifies when all heads have reached their endpoints. A stationary
write updates every endpoint, after which the gauge's origin tells every head
when to halt. Each physical head can move in its own fixed direction.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.InstallPass
open IntegerMultiplication TM

variable {A I : Type}

/-- Positive heads travel right from zero and negative heads travel left. -/
noncomputable def gaugePos (positive : I → Bool) (j : I) (p : ℕ) : ℤ :=
  if positive j then (p : ℤ) else -(p : ℤ)

@[simp] theorem gaugePos_zero (positive : I → Bool) (j : I) : gaugePos positive j 0 = 0 := by
  simp [gaugePos]

end Uniform.InstallPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCandidate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal unary executor of an effective family of staged candidate programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2 ScheduleMachine
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

structure Ports (A I : Type) where
  inp : I
  out : I
  blank : A
  sep : A
  bit : Bool → A
  decode : A → Option Bool
  distinct : out ≠ inp
  letters : Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank
  decoding : decode blank = none ∧ ∀ b, decode (bit b) = some b

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCycle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated handoff between the controller and the physical digit routine

The two finite transition tables share one bank of tapes. A paused controller
starts the digit routine. A returning digit routine resumes the controller at
a fixed instruction. Each handoff is one stationary physical transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCycle

open IntegerMultiplication TM

variable {A C D I : Type}

/-- The calling convention is fixed independently of the digit index. -/
structure Driver (A C D I : Type) where
  controller : Rule A C I
  digit : Rule A D I
  paused : C → Bool
  start : D
  resume : C

noncomputable def controller (x : Config A C I) : Config A (C ⊕ D) I := ⟨.inl x.pc,x.tape⟩

namespace Driver

variable (g : Driver A C D I)

noncomputable def rule : Rule A (C ⊕ D) I
  | .inl q, h => match g.controller q h with
    | some (q',op) => some (.inl q',op)
    | none => if g.paused q then some (.inr g.start,fun i => (h i,.stay)) else none
  | .inr q, h => match g.digit q h with
    | some (q',op) => some (.inr q',op)
    | none => some (.inl g.resume,fun i => (h i,.stay))

end Driver
end StagingCycle

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Turning a staged request into physical input and output tapes

The first scan empties the source stack and translates its digits onto the
destination tape. On the return scan the source head moves left once for every
bit, skipping the delimiter. It thereby comes to rest at the top address of
the future double-width product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCopy

open IntegerMultiplication IntegerMultiplication.TM

structure Alphabet (X : Type) where
  blank : X
  mark : X
  src : Option Bool → X
  dst : Option Bool → X
  readSrc : X → Option (Option Bool)
  readDst : X → Option (Option Bool)
  src_ok : ∀ a, readSrc (src a) = some a
  end_src : readSrc blank = none
  dst_ok : ∀ a, readDst (dst a) = some a
  end_dst : readDst mark = none
  mark_ne_blank : mark ≠ blank
  dst_ne_blank : ∀ a, dst a ≠ blank

namespace Alphabet

/-- A three-letter decoder on a larger tape alphabet. -/
noncomputable def decode {X : Type} [DecidableEq X] (enc : Option Bool → X) (v : X) : Option (Option Bool) :=
  if v = enc none then some none else if v = enc (some false) then some (some false)
  else if v = enc (some true) then some (some true) else none

theorem decode_enc {X : Type} [DecidableEq X] {enc : Option Bool → X}
    (h : Function.Injective enc) (a : Option Bool) : decode enc (enc a) = some a := by
  cases a with
  | none => simp [decode]
  | some b => cases b <;> simp [decode,h.eq_iff]

theorem decode_other {X : Type} [DecidableEq X] {enc : Option Bool → X} {v : X}
    (h : ∀ a, v ≠ enc a) : decode enc v = none := by simp [decode,h]

/-- Construct the alphabet from two injective encodings of the request letters.
The two encodings may share any of their symbols. -/
noncomputable def ofEncoders {X : Type} [DecidableEq X] (b m : X) (src dst : Option Bool → X)
    (hs : Function.Injective src) (hd : Function.Injective dst) (hm : m ≠ b)
    (hsb : ∀ a, b ≠ src a) (hdb : ∀ a, dst a ≠ b) (hdm : ∀ a, m ≠ dst a) : Alphabet X :=
  ⟨b,m,src,dst,decode src,decode dst,decode_enc hs,decode_other hsb,decode_enc hd,
    decode_other hdm,hm,hdb⟩

end Alphabet

inductive Phase | start | mark | copy | back | done deriving DecidableEq

noncomputable instance instFintypePhase : Fintype Phase where
  elems := {.start, .mark, .copy, .back, .done}
  complete p := by cases p <;> decide

noncomputable def both {α : Type*} (s d : α) : Bool → α
  | false => s
  | true => d

noncomputable def cfg {X : Type} (phase : Phase) (s d : Tape X) : Config X Phase Bool := ⟨phase,both s d⟩

noncomputable def rule {X : Type} (e : Alphabet X) : Rule X Phase Bool
  | .start, r => some (.mark,both (r false,.stay) (r true,.left))
  | .mark, r => some (.copy,both (r false,.stay) (e.mark,.right))
  | .copy, r => match e.readSrc (r false) with
    | some a => some (.copy,both (e.blank,.right) (e.dst a,.right))
    | none => some (.back,both (e.blank,.stay) (r true,.left))
  | .back, r => match e.readDst (r true) with
    | some a => some (.back, both (r false,if a.isSome then .left else .stay) (r true,.left))
    | none => some (.done, both (r false,.stay) (e.blank,.right))
  | .done, _ => none

noncomputable def zip {X : Type} (blank : X) (p : ℤ) (l r : List X) : Tape X :=
  ⟨p,fun | .ofNat n => r[n]?.getD blank | .negSucc n => l[n]?.getD blank⟩

@[simp] theorem zip_head {X : Type} (blank : X) (p : ℤ) (l r : List X) :
    (zip blank p l r).view 0 = r.head?.getD blank := by cases r <;> rfl

@[simp] theorem zip_left_blank {X : Type} (b : X) (p : ℤ) (r : List X) :
    zip b p [b] r = zip b p [] r := by
  unfold zip
  congr 1
  funext i
  cases i with
  | ofNat => rfl
  | negSucc n => cases n <;> rfl

/-- Delimiter-separated public request, with digits stored most significant first. -/
noncomputable def word (x y : List Bool) : List (Option Bool) := x.map some ++ none :: y.map some

@[simp] theorem word_length (x y : List Bool) : (word x y).length = x.length + y.length + 1 := by
  simp [word,add_assoc]

@[simp] theorem word_bits (x y : List Bool) :
    (word x y).countP Option.isSome = x.length+y.length := by
  simp [word,List.countP_append,List.countP_map,Function.comp_def]

@[simp] theorem done_halts {X : Type} (e : Alphabet X) (s d : Tape X) :
    advance (rule e) (cfg .done s d) = none := rfl

end StagingCopy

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

open IntegerMultiplication TM StagingPorts Bits

variable {J I Q X : Type} [DecidableEq J] [DecidableEq X] [Fintype I]

noncomputable abbrev PC (Q I : Type) := (StagingCopy.Phase ⊕ Q) ⊕ (Option I → Reset.Phase)

noncomputable def start : PC Q I := .inl (.inl .start)

end StagingDigit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

open IntegerMultiplication TM Routing
variable {A I : Type}
  {Q : ℕ → Type}
  {m : ∀ j, Rule A (Q j) I}

noncomputable abbrev X := ℕ × (ℕ × ℕ)
theorem idx : Computable fun x : X => x.1 := Computable.fst
theorem state : Computable fun x : X => x.2.1 := Computable.fst.comp Computable.snd
theorem heads : Computable fun x : X => x.2.2 := Computable.snd.comp Computable.snd

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingControl
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical controller with fixed stack-bottom coordinates

A faithful stack at a given bottom determines the entire physical tape.
Consequently every bounded controller segment has a unique physical start
and finish on the same bottom coordinates, even across a parked digit call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingControl

open IntegerMultiplication

variable {A Q I : Type}

noncomputable def tape (bottom : ℤ) (s : List A) : TM.Tape (Option A) :=
  ⟨bottom-(s.length : ℤ),SM.display s⟩

noncomputable def tapes (bottom : I → ℤ) (s : I → List A) : I → TM.Tape (Option A) :=
  fun j => tape (bottom j) (s j)

end StagingControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical loop around a staged digit call

Only the fixed controller runs between successive digit calls. Each call
receives the complete marked bank at the digit request and returns the same
bank with the reply in register one and every private tape restored. Both
stationary phase changes are charged at every digit pair.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits TM

variable {I D : Type}

noncomputable def radius (C n : ℕ) := 4*(C+50)*(n+1)

end StagingOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProtection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An unconditional outer space bound for staged candidate attempts

The fixed rule guards all transitions, including digit calls and publication.
The shadow of its designated raw output has no outer fence symbols, even on
the unused cells outside the answer. Both protections operate in parallel with
the attempted transition and add no steps to a successful run.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProtection

open IntegerMultiplication TM Code Bits

noncomputable section

noncomputable def Rpub (C n : ℕ) := StagingOuter.radius C n

end
end StagingProtection

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows for the retry-on-rejection rule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.EffectiveRows

open IntegerMultiplication TM

variable {A I : Type}
  {Q : ℕ → Type}
  {m : ∀ j, Rule A (Q j) I}

/-- The upper half of the product numbering contains exactly the states flagged true. -/
noncomputable def boolFirst (count : ℕ → ℕ) (j rank : ℕ) : Bool := decide (count j ≤ rank)

end Generator.EffectiveRows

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
open IntegerMultiplication TM Universal

/-- The successor of ordinal `i` encodes template `j+1` and exponent `k` exactly
when `i = Nat.pair j k`. -/
noncomputable def template (i : ℕ) := i.unpair.1 + 1
noncomputable def split (i : ℕ) := i.unpair.2

@[simp] theorem template_pair (j k : ℕ) : template (Nat.pair j k) = j+1 := by simp [template]
@[simp] theorem split_pair (j k : ℕ) : split (Nat.pair j k) = k := by simp [split]

variable {A I F : Type} {Q : ℕ → Type}
variable (fallback : Rule A F I) (fast : ∀ i, Rule A (Q i) I)

noncomputable abbrev State (F : Type) (Q : ℕ → Type) : ℕ → Type
  | 0 => F
  | i+1 => Q i

noncomputable def entry (f : F) (e : ∀ i, Q i) : ∀ i, State F Q i
  | 0 => f
  | i+1 => e i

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

open IntegerMultiplication TM Code Bits

 def block (C : ℕ) := 4*(C+50)

inductive Phase (C : ℕ)
  | emit (j : Fin (block C)) | scan | back | done
  deriving Fintype, DecidableEq

end StagingWidth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the literal letters of a staged serialization header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open IntegerMultiplication.Code

noncomputable def tallyBytes (k : ℕ) : List ℕ := k.rec [1] fun _ prev => 0::1::prev

/-- The default outside the header is the node code. -/
noncomputable def headerLetter (k j : ℕ) : ℕ := (0::tallyBytes k ++ [0]).getD j 0

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed instruction cases and counter destinations of the staged serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open IntegerMultiplication TM Code

/-- The destination field either gives a fixed state or advances one of the
two counters. The header entry is used after the rewind on the input tape. -/
noncomputable def destination (k q token : ℕ) : ℕ :=
  if token = 9 then
    let j := q-9+1
    if j < 2^k then 9+j else 0
  else if token = 10 then 9+2^k
  else if token = 11 then
    let j := q-(9+2^k)+1
    if j < 2*k+3 then 9+2^k+j else 2
  else token

noncomputable def resolve (k q : ℕ) (ins : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if ins.1 = 12 then none else some (destination k q ins.1,ins.2)

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable physical transition rows for the staged operand serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open IntegerMultiplication

/-- Identify the finite instruction case, including the header letter selected
by the current header counter. -/
noncomputable def mode (k q : ℕ) : ℕ :=
  if q < 9 then q else if q < 9+2^k then 9 else 10+headerLetter k (q-(9+2^k))

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common accounting function for the emitted fixed-candidate stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open IntegerMultiplication FixedCandidate FixedLayer Filter
open IntegerMultiplication.Code

noncomputable def LinearArena (s : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ᶠ n in atTop, s n ≤ C*(n+1)

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalKernelProfiles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining the actual time and space profiles of the six transport programs

Both CRT directions are run once at each multiplication. Within each Fourier
word the per-row clock covers its permutation and Walsh directions. A full
CRT time bound is therefore kept out of the per-row clock. Peak space can be
shared by all six programs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code FixedPoint FixedLayer SynchronizedPermutationBudget Filter

inductive TransportKind
  | crt (inverse : Bool)
  | permutation (adjoint : Bool)
  | walsh (adjoint : Bool)
  deriving DecidableEq

namespace TransportKind

noncomputable def all : List TransportKind :=
  [.crt false,.crt true,.permutation false,.permutation true,.walsh false,.walsh true]

noncomputable def perRow {P : Type} (ticks : TransportKind → P → ℕ → ℕ) : TransportKind → P → ℕ → ℕ
  | .crt _,_,_ => 0
  | .permutation d,p,n => ticks (.permutation d) p n
  | .walsh d,p,n => ticks (.walsh d) p n

end TransportKind

/-- An input-length estimate for an entire forward or inverse CRT, including
every stage of its directory. -/
noncomputable def RouteBound (γ : ℝ) (clock : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (clock n : ℝ) ≤ C*n*logScale n^γ

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveHeaders
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source family for selected-Walsh piece headers

One interpreter reads both template parameters and the compact width rulers.
Its program and polynomial exponent are uniform. Specialization prepends the
parameter pair as a computably emitted program literal.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Carry Staff Strip PhysicalWalshNode GeneratorSyntax

variable {I : Type} {r : Regime I} {a b k s w j t : I → ℕ}

theorem digitAt (ha : Realizes r a) (base : ∀ i, 1 < a i) (hs : Realizes r s)
    (hj : Realizes r j) : Realizes r (fun i => digit (a i) (s i) (j i)) := by
  let radix := Figure.of_spoken ha
  have value := (((Figure.of_spoken (hs.dividing (Realizes.fix 2))).quotients
    (radix.repeated hj)).modded radix)
  apply value.pay
  exact (diameter a ha).mono fun i => (Nat.mod_lt _ (by have := base i; omega : 0<a i)).le

/-- Only valid template choices are needed by the joint interpreter. -/
noncomputable abbrev Instance := {p : ℕ×ℕ // 1<p.1 ∧ 0<p.2} × (ℕ×ℕ×ℕ)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherPermutation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable gathering of selected binary coordinate positions

The mask is given in increasing bit position. Positions with a true mask bit
fill the low part of the gathered address, preserving their order, and the
remaining positions fill the high part in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherMask

noncomputable def order (mask : List Bool) : List (Fin mask.length) :=
  (List.finRange mask.length).filter mask.get ++
    (List.finRange mask.length).filter (fun i => !(mask.get i))

theorem order_perm (mask : List Bool) : (order mask).Perm (List.finRange mask.length) :=
  List.filter_append_perm _ _

@[simp] theorem length_order (mask : List Bool) : (order mask).length = mask.length :=
  (order_perm mask).length_eq.trans List.length_finRange

/-- Map an original bit position to its position in the gathered address. -/
noncomputable def perm (mask : List Bool) : Equiv.Perm (Fin mask.length) :=
  (List.Nodup.getEquivOfForallMemList (order mask)
    ((order_perm mask).nodup_iff.mpr (List.nodup_finRange _))
    (fun i => (order_perm mask).mem_iff.mpr (List.mem_finRange i))).symm.trans
    (finCongr (length_order mask))

theorem forward_idxOf (mask : List Bool) (i : Fin mask.length) :
    (perm mask i).val = (order mask).idxOf i := rfl

theorem backward_get (mask : List Bool) (i : Fin mask.length) :
    (perm mask).symm i = (order mask).get (i.cast (length_order mask).symm) := rfl

/-- Inverse positions can be emitted directly by mapping the two ordered lists. -/
theorem inverse_list {α : Type*} (mask : List Bool) (f : Fin mask.length → α) :
    (List.ofFn fun i => f ((perm mask).symm i)) = (order mask).map f := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_ofFn,List.getElem_map,backward_get]
    rfl

theorem mask_eq (m : List Bool) : (List.finRange m.length).map m.get = m := by
  rw [← List.ofFn_eq_map, List.ofFn_get]

theorem true_count {m : List Bool} (l : List (Fin m.length)) :
    (l.filter m.get).length = (l.map m.get).count true := by
  simp [List.count_eq_countP,List.countP_map,← List.countP_eq_length_filter,Function.comp_def]

  rfl

theorem false_count {m : List Bool} (l : List (Fin m.length)) :
    (l.filter (fun i => !(m.get i))).length = (l.map m.get).count false := by
  simp [List.count_eq_countP,List.countP_map,← List.countP_eq_length_filter,Function.comp_def]

theorem filter_rank {n : ℕ} (p : Fin n → Bool) (i : Fin n) (hp : p i = true) :
    ((List.finRange n).filter p).idxOf i = (((List.finRange n).take i.val).filter p).length := by
  let l := List.finRange n
  have hi : i.val < l.length := by simp [l]
  have he : l[i.val] = i := by simp [l]
  have no : i ∉ (l.take i.val).filter p := by
    intro h
    have h' := (List.mem_take_iff_idxOf_lt (List.mem_finRange i)).mp (List.mem_filter.mp h).1
    simp at h'
  have split : l = l.take i.val ++ (i :: l.drop (i.val+1)) := by
    conv_lhs => rw [← List.take_append_drop i.val l, List.drop_eq_getElem_cons hi,he]
  change (l.filter p).idxOf i = _
  conv_lhs => rw [split, List.filter_append, List.filter_cons_of_pos hp,
    List.idxOf_append_of_notMem no, List.idxOf_cons_self, Nat.add_zero]

theorem forward_rank (mask : List Bool) (i : Fin mask.length) :
    (perm mask i).val = if mask.get i then (mask.take i.val).count true
      else mask.count true + (mask.take i.val).count false := by
  rw [forward_idxOf,order]
  cases h : mask.get i with
  | true =>
    rw [List.idxOf_append_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i,h⟩),
      filter_rank _ i h, true_count, List.map_take,mask_eq]
    rfl
  | false =>
    have no : i ∉ (List.finRange mask.length).filter mask.get := by simp only [List.mem_filter,h,Bool.false_eq_true,and_false,not_false_eq_true]
    rw [List.idxOf_append_of_notMem no, filter_rank _ i (by simp only [h,Bool.not_false]),
      false_count,true_count,List.map_take,mask_eq]
    rfl

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherFinite
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical gather controls for finite sets of address bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

variable {k : ℕ}

/-- One tape flag per bit position, in increasing least-significant-bit order. -/
noncomputable def flags (bits : Finset (Fin k)) : List Bool := List.ofFn (fun i => decide (i ∈ bits))

@[simp] theorem flags_length (bits : Finset (Fin k)) : (flags bits).length = k := List.length_ofFn

@[simp] theorem flags_count (bits : Finset (Fin k)) : (flags bits).count true = bits.card := by
  have en : ((List.finRange k).toFinset.filter (· ∈ bits)) = bits := by ext; simp
  rw [flags,List.ofFn_eq_map,List.count_eq_countP,List.countP_map,← en]
  simpa [en,Function.comp_def] using
    ((List.nodup_finRange k).card_eq_countP (P := fun i => i ∈ bits)).symm

/-- The routing permutation from the physical mask readout, indexed by the
original bit width. -/
noncomputable def gatherPerm (bits : Finset (Fin k)) : Equiv.Perm (Fin k) :=
  (finCongr (flags_length bits)).permCongr (GatherMask.perm (flags bits))

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeXorBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address bits of an aligned column XOR

The active axis slots occupy consecutive equal-width windows in MSF order.
Their low-to-high offsets are independent of the two spectator ranges. A
column XOR consequently copies an entire masked integer window into another
by bitwise XOR and preserves all other positions, including prefix bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
namespace XorBits
open IntegerMultiplication KernelPass KernelScaleLayout FlatWalshKernel

/-- Little-endian position of the lowest bit of an axis. -/
noncomputable def offset {a : ℕ} (L : ℕ) (i : Fin (a+1)) := (a-i.val)*L

/-- Apply the lower `width` bits of the source window to the destination. -/
noncomputable def window (src dst width n : ℕ) := n ^^^ ((n/2^src)%2^width*2^dst)

@[simp] theorem window_zero (src dst n : ℕ) : window src dst 0 n = n := by simp [window,Nat.mod_one]

end XorBits
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named effective padding command

The shared interpreter reads the radix and fanout alongside the two
width counters. Specialization emits those two constants before entering
the interpreter. Every template uses the same finite register set.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PaddingCommand

open IntegerMultiplication Code Staff Strip Carry GeneratorSyntax
open PaddingHeader (extra)

structure Descriptor where
  A : ℕ
  W : ℕ
  k : ℕ
  s : ℕ
  radix : 1 < A

noncomputable def scale (v : Descriptor) := v.A + v.W + v.k + v.s

noncomputable def num (v : Descriptor) := 2^v.k
noncomputable def surplus (v : Descriptor) := extra v.A v.W v.k v.s

end PhysicalWalsh.PaddingCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit cutoff for sparse spectator padding

A lower bound on the logarithm makes the total selected width small enough
to reserve one spectator bit for every fanout bit at every recursion level.
The bound works for every template radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.SparseCutoff

/-- A dyadic cutoff uniform for all sparsity coefficients at most `G+1`. -/
noncomputable def threshold (G W : ℕ) := 2^(2*((W+1)*(G+1)))

end PhysicalWalsh.SparseCutoff

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedAt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable cutoff for the original-order physical Walsh command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code KernelPass FixedPoint PhysicalWalshNode Matrix

/-- A bound on the width at which all three interfaces accept their inputs. -/
noncomputable def selectedCutoff (router G W M : ℕ) :=
  max router (max (SparseCutoff.threshold G W) (precisionCutoff M))

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedCRTProcedure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two effective CRT procedures for the joint multiplication selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code FixedPoint

noncomputable section

theorem mid_pos (j : ℕ) : 0 ≤ Generator.midExponent j := by unfold Generator.midExponent; positivity

theorem mid_le_one (j : ℕ) : Generator.midExponent j ≤ 1 := by
  have hd : 0 < 2*((j:ℝ)+2) := by positivity
  have h : 1/(2*((j:ℝ)+2)) ≤ (1:ℝ)/2 := (div_le_iff₀ hd).2 (by nlinarith [(show 0 ≤ (j:ℝ) by positivity)])
  unfold Generator.midExponent
  linarith

end
end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end


