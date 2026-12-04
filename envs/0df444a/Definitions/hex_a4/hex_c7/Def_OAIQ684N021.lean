-- Prove2me | Definitions.hex_a4.hex_c7.Def_OAIQ684N021
-- name    : OAIQ684N021
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:32:12.386329+00:00
-- url     : https://prove2.me/theorems/a4c7f333-212f-56ff-b735-59e8a9737560
-- title:
--   Definitions bundle OAIQ684N021 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 633 declarations of OpenAI's Lean: 515 definitions, 7 inductive types or structures, 4 instances and 107 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.DigitPacking.affineRuler`, `OAI.Computability.NearSquareRoot.DigitPacking.rulers`, `OAI.Computability.NearSquareRoot.FixedCandidate.Packet`, `OAI.Computability.NearSquareRoot.FixedCandidate.alignProduct`, `OAI.Computability.NearSquareRoot.FixedCandidate.attachRecords`, `OAI.Computability.NearSquareRoot.FixedCandidate.rulers`, `OAI.Computability.NearSquareRoot.FixedPoint.RawPhasePacket`, `OAI.Computability.NearSquareRoot.FixedPoint.atResidue`, `OAI.Computability.NearSquareRoot.FixedPoint.decodePacket`, `OAI.Computability.NearSquareRoot.FixedPoint.directoryScale`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseStageTicket`, `OAI.Computability.NearSquareRoot.FixedPoint.prefixWords`, `OAI.Computability.NearSquareRoot.FixedPoint.productArray`, `OAI.Computability.NearSquareRoot.FixedPoint.scheduledBlockPhase`, `OAI.Computability.NearSquareRoot.FixedPoint.seededPacket`, `OAI.Computability.NearSquareRoot.FixedPoint.setWidths`, `OAI.Computability.NearSquareRoot.FixedPoint.tableWords`, `OAI.Computability.NearSquareRoot.FixedPoint.volumeWord`, `OAI.Computability.NearSquareRoot.FlatWalshNode.NodeAddress`, `OAI.Computability.NearSquareRoot.FlatWalshNode.bankChart`, `OAI.Computability.NearSquareRoot.FlatWalshNode.chart`, `OAI.Computability.NearSquareRoot.FlatWalshNode.complexAt`, `OAI.Computability.NearSquareRoot.FlatWalshNode.laneChart`, `OAI.Computability.NearSquareRoot.FlatWalshNode.laneRect`, `OAI.Computability.NearSquareRoot.FlatWalshNode.nodeIsometry`, `OAI.Computability.NearSquareRoot.FlatWalshNode.rect`, `OAI.Computability.NearSquareRoot.FlatWalshNode.rowPos`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.codeLetter`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.eval`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.field`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.fixedPhase`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.headerMode`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.instruction`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.phaseMode`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.split`, `OAI.Computability.NearSquareRoot.Generator.SerializeRows.states`, `OAI.Computability.NearSquareRoot.Generator.Staged.axes`, `OAI.Computability.NearSquareRoot.Generator.Staged.coverage`, `OAI.Computability.NearSquareRoot.Generator.Staged.entry` and 482 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `NearSquareRoot_FixedCandidateProduct`, `NearSquareRoot_FixedCandidateReadout`, `NearSquareRoot_InterchangeCalls`, `NearSquareRoot_InterchangeCenterThick`, `NearSquareRoot_InterchangeFatRecursion`, `NearSquareRoot_InterchangeMixed`, `NearSquareRoot_InterchangeOpcodeCodec`, `NearSquareRoot_InterchangeOuterReserves`, `NearSquareRoot_InterchangePivotBatch`, `NearSquareRoot_InterchangeROMAddressAffineClock`, `NearSquareRoot_InterchangeROMAddressAffineNativeRows`, `NearSquareRoot_InterchangeROMAddressAffineProgram`, `NearSquareRoot_InterchangeROMAddressAffineWidth`, `NearSquareRoot_InterchangeROMAddressAffineWidthClock`, `NearSquareRoot_InterchangeROMAddressDescriptor`, `NearSquareRoot_InterchangeROMAddressGather`, `NearSquareRoot_InterchangeROMAddressMajorant`, `NearSquareRoot_InterchangeROMAddressOpcode`, `NearSquareRoot_InterchangeROMAddressPivot`, `NearSquareRoot_InterchangeROMAddressStep`, `NearSquareRoot_InterchangeROMAddressWord`, `NearSquareRoot_InterchangeROMAffineStatic`, `NearSquareRoot_InterchangeROMBankNative`, `NearSquareRoot_InterchangeROMBankRulers`, `NearSquareRoot_InterchangeROMBankRulersCount`, `NearSquareRoot_InterchangeROMBankRulersPrepare`, `NearSquareRoot_InterchangeROMBankRulersRun`, `NearSquareRoot_InterchangeROMDriver`, `NearSquareRoot_InterchangeROMExpose`, `NearSquareRoot_InterchangeROMFrontBound`, `NearSquareRoot_InterchangeROMFrontCost`, `NearSquareRoot_InterchangeROMFrontPrepare`, `NearSquareRoot_InterchangeROMLeaf`, `NearSquareRoot_InterchangeROMLeafCommand`, `NearSquareRoot_InterchangeROMLeafMasks`, `NearSquareRoot_InterchangeROMLeafMasksBank`, `NearSquareRoot_InterchangeROMLeafMasksNative`, `NearSquareRoot_InterchangeROMLeafMasksShape`, `NearSquareRoot_InterchangeROMLegalWord`, `NearSquareRoot_InterchangeROMOuterCost`, `NearSquareRoot_InterchangeROMOuterGeometry`, `NearSquareRoot_InterchangeROMOuterNative`, `NearSquareRoot_InterchangeROMOuterRulers`, `NearSquareRoot_InterchangeROMOuterRulersCommand`, `NearSquareRoot_InterchangeROMOuterRulersPrice`, `NearSquareRoot_InterchangeROMOuterRulersTemplate`, `NearSquareRoot_InterchangeROMPrelude`, `NearSquareRoot_InterchangeROMRecursionThick`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrection`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionLeaf`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionNative`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionPacket`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalLift`, `NearSquareRoot_InterchangeROMRepairPhysicalMask`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskEmit`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskNative`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalPayload`, `NearSquareRoot_InterchangeROMRepairPhysicalSelected`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedSweepPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankConcrete`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepConcrete`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepCost`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepLinear`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepPriceHeader`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepTableLanes`, `NearSquareRoot_InterchangeROMStageSelectWord`, `NearSquareRoot_InterchangeROMStageSelectWordUniform`, `NearSquareRoot_InterchangeROMStageTablePhysical`, `NearSquareRoot_InterchangeROMStageVerifyPayload`, `NearSquareRoot_InterchangeROMStars`, `NearSquareRoot_InterchangeROMStarsNative`, `NearSquareRoot_InterchangeROMStarsPrice`, `NearSquareRoot_InterchangeROMTableMaskRows`, `NearSquareRoot_InterchangeRepairPhysical`, `NearSquareRoot_InterchangeRequestHeader`, `NearSquareRoot_InterchangeSpectralRequest`, `NearSquareRoot_KernelPassMix`, `NearSquareRoot_KernelScaleLayout`, `NearSquareRoot_PhysicalWalshBaseField`, `NearSquareRoot_PhysicalWalshBoundary`, `NearSquareRoot_PhysicalWalshChildAdapter`, `NearSquareRoot_PhysicalWalshCompileBase`, `NearSquareRoot_PhysicalWalshCompileChildAdapterSpec`, `NearSquareRoot_PhysicalWalshCompileChildRun`, `NearSquareRoot_PhysicalWalshCompileDispatch`, `NearSquareRoot_PhysicalWalshCompileFrameHeader`, `NearSquareRoot_PhysicalWalshCompileFrameValues`, `NearSquareRoot_PhysicalWalshCompileFrames`, `NearSquareRoot_PhysicalWalshCompileInteriorEnds`, `NearSquareRoot_PhysicalWalshCompileLowWalk`, `NearSquareRoot_PhysicalWalshCompileNodeTrace`, `NearSquareRoot_PhysicalWalshCompileRect`, `NearSquareRoot_PhysicalWalshGrouped`, `NearSquareRoot_PhysicalWalshGroupedFixed`, `NearSquareRoot_PhysicalWalshNodeBase`, `NearSquareRoot_PhysicalWalshNodeCall`, `NearSquareRoot_PhysicalWalshNodeConjugate`, `NearSquareRoot_PhysicalWalshNodeGuard`, `NearSquareRoot_PhysicalWalshNodeSpec`, `NearSquareRoot_PhysicalWalshNodeSwap`, `NearSquareRoot_PhysicalWalshOdd`, `NearSquareRoot_PhysicalWalshOddCoordinates`, `NearSquareRoot_PhysicalWalshPacked`, `NearSquareRoot_PhysicalWalshPaddingCommand`, `NearSquareRoot_PhysicalWalshPieceExecution`, `NearSquareRoot_PhysicalWalshSwapIdle`, `NearSquareRoot_PhysicalWalshSwapPrefixCommand`, `NearSquareRoot_PhysicalWalshXorCanonical`, `NearSquareRoot_PhysicalWalshXorDusk`, `NearSquareRoot_PhysicalWalshXorForestCommand`, `NearSquareRoot_PhysicalWalshXorSweep`, `NearSquareRoot_PhysicalWalshXorWindow`, `NearSquareRoot_PrecisionActualBlockPhase`, `NearSquareRoot_PrecisionActualPhasePass`, `NearSquareRoot_PrecisionCarry`, `NearSquareRoot_PrecisionDigitGridTask`, `NearSquareRoot_PrecisionEffectiveFactor`, `NearSquareRoot_PrecisionFlatWalshKernel`, `NearSquareRoot_PrecisionFlatWalshKernelAddress`, `NearSquareRoot_PrecisionFlatWalshLaneNorm`, `NearSquareRoot_PrecisionFlatWalshNodeIdeal`, `NearSquareRoot_PrecisionFlatWalshNodeIndex`, `NearSquareRoot_PrecisionFlatWalshNodePlan`, `NearSquareRoot_PrecisionGridCarry`, `NearSquareRoot_PrecisionGridInstruction`, `NearSquareRoot_PrecisionGridPass`, `NearSquareRoot_PrecisionGridTableInput`, `NearSquareRoot_PrecisionMaskedCarry`, `NearSquareRoot_PrecisionNodeChild`, `NearSquareRoot_PrecisionNodePlanStep`, `NearSquareRoot_PrecisionNodeRecursion`, `NearSquareRoot_PrecisionPhaseTicket`, `NearSquareRoot_PrecisionPieceEstimate`, `NearSquareRoot_PrecisionPieceTrajectory`, `NearSquareRoot_PrecisionPlacedSlot`, `NearSquareRoot_PrecisionPlanNode`, `NearSquareRoot_PrecisionPlanXor`, `NearSquareRoot_PrecisionProductPass`, `NearSquareRoot_PrecisionRecordArithmetic`, `NearSquareRoot_PrecisionRecursiveWalsh`, `NearSquareRoot_PrecisionSlotRows`, `NearSquareRoot_PrecisionSqrtRescale`, `NearSquareRoot_PrecisionSqrtSetup`, `NearSquareRoot_ScheduleGeneratorStaged`, `NearSquareRoot_ScheduleGeneratorStagedAttempt`, `NearSquareRoot_ScheduleGeneratorStagedFinal`, `NearSquareRoot_ScheduleGeneratorStagedPositive`, `NearSquareRoot_ScheduleGeneratorStagedPrelude`, `NearSquareRoot_ScheduleGeneratorStagedPrograms`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRows`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRowsHeader`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRowsStates`, `NearSquareRoot_ScheduleGeneratorStagingSerializeRowsTable`, `NearSquareRoot_ScheduleRegisterLoomROM`, `NearSquareRoot_ScheduleRegisterTable`, `NearSquareRoot_ScheduleRegisterTableEffective`, `NearSquareRoot_ScheduleStagingBlocks`, `NearSquareRoot_ScheduleStagingComparisonPositive`, `NearSquareRoot_ScheduleStagingComparisons`, `NearSquareRoot_ScheduleStagingControl`, `NearSquareRoot_ScheduleStagingFailure`, `NearSquareRoot_ScheduleStagingFallback`, `NearSquareRoot_ScheduleStagingFallbackComparison`, `NearSquareRoot_ScheduleStagingFallbackLayout`, `NearSquareRoot_ScheduleStagingFallbackRoute`, `NearSquareRoot_ScheduleStagingFamily`, `NearSquareRoot_ScheduleStagingLetters`, `NearSquareRoot_ScheduleStagingMarks`, `NearSquareRoot_ScheduleStagingOuter`, `NearSquareRoot_ScheduleStagingOuterOutput`, `NearSquareRoot_ScheduleStagingProduct`, `NearSquareRoot_ScheduleStagingProtection`, `NearSquareRoot_ScheduleStagingReject`, `NearSquareRoot_ScheduleStagingSerialize`, `NearSquareRoot_ScheduleStagingSerializeBody`, `NearSquareRoot_ScheduleStagingSerializeCheck`, `NearSquareRoot_ScheduleStagingSerializeRewind`, `NearSquareRoot_ScheduleStagingSerializeTape`, `NearSquareRoot_ScheduleStagingStartupCandidate`, `NearSquareRoot_ScheduleStagingStartupExecution`, `NearSquareRoot_ScheduleStagingStartupReject`, `NearSquareRoot_ScheduleStagingStartupRoute`, `NearSquareRoot_ScheduleStagingStartupRun`, `NearSquareRoot_ScheduleStagingWidth`, `NearSquareRoot_SynchronizedBatchPhaseRead`, `NearSquareRoot_SynchronizedPermutationSweepEmit`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N011`, `OAIQ684N012`, `OAIQ684N013`, `OAIQ684N014` and `OAIQ684N016` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N024`, `OAIQ684N030`, `OAIQ684N031`, `OAIQ684N032`, `OAIQ684N033`, `OAIQ684N034` and `OAIQ684N036`; the statements `OAI_Computability_NearSquareRoot_FixedLayer_compiledPieceProfilesFor`, `OAI_Computability_NearSquareRoot_FixedLayer_phaseRowBranch`, `OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_selectedFactor`, `OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_adjoint_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_branch_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_conditional_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_dilation_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_idleWalsh_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_one_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_outer_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_spectrum_q684` and `OAI_Computability_NearSquareRoot_PhaseTable_computeAngle_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedLayer_compiledPieceProfilesFor`, `OAI_Computability_NearSquareRoot_FixedLayer_selectedFactor`, `OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_adjoint_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_branch_q684` and `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_conditional_q684`.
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
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_80.hex_b5.Def_OAIQ684N011
import Definitions.hex_42.hex_36.Def_OAIQ684N012
import Definitions.hex_80.hex_25.Def_OAIQ684N013
import Definitions.hex_ed.hex_c2.Def_OAIQ684N014
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitGridTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Loading variable-width radix digits into uniform complex records

The fraction and component rulers are manufactured once from the address
width. The list ruler then controls copying this header for each physical slot;
a final lockstep scan shifts and resizes each digit and writes both components.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open NearSquareRoot.FixedPoint IntegerMultiplication.Brief

noncomputable def affineRuler (a c : ℕ) (t : Tally) : Tally :=
  (t.map fun _ => tally a).flatten ++ tally c

noncomputable def rulers (k : ℕ) := (tally (fractionBits k), tally (componentBits k+1))

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical pointwise multiplication of two encoded complex arrays

The inputs have separate address-ordered operand lists and one precision
ruler. Pairing, ruler replication, all signed arithmetic, both fractional
shifts, and the final output copy are charged. The bounded-space execution
reuses the work tapes for every record at a single dispatcher.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

section Adjustment
variable {I : Type} (N k : I → ℕ) (r : I → Tally) (a b : (i : I) → Fin (N i) → Dusk.Pair)

noncomputable def tuples (i : I) := List.ofFn fun j => (a i j, r i, b i j)

end Adjustment

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical pointwise product between the two transform calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code FixedPoint DigitPacking Space

noncomputable abbrev Packet := Tally × List Dusk.Pair

noncomputable def alignProduct (p : Packet × Packet) := (p.1.1, p.1.2, p.2.2)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From recovered coefficients to the fixed-width binary product

In radix `2^b`, the carry pass needs just three layers of the P192
`harvest` algorithm when each recovered coefficient fits into `3*b`
bits. The same three-layer program handles every operand and radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits Finset

/-- Three P192 `harvest` passes accumulate the coefficient words. Width reduction
and reversal write the answer in the input convention, including leading zeros. -/
noncomputable def finishCarry (p : Tally × Lea.Trigger) : Word :=
  (resize (p.1, Lea.harvest 3 p.2)).reverse

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing a recovered coefficient stream to the carry program

The shared natural input length, radix and fractional precision are given as
unary rulers. The scan recovers and resizes each coefficient to three radix
blocks before the carry pass. Its two carried parameters are preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Working packet from the end of the inverse CRT permutation: input width,
radix width, fractional precision and the marked grid records in natural order. -/
noncomputable def decodePacket {m w : ℕ} (n b p : ℕ) (x : Fin m → Dusk.Grain w) :
    Tally × Tally × Tally × List Dusk.Pair :=
  (tally n, tally b, tally p, List.ofFn (fun j => Dusk.mark (x j)))

noncomputable def setWidths (i : Tally × Tally × Tally × List Dusk.Pair) :
    Tally × Tally × (Tally × Tally) × List Dusk.Pair :=
  (i.1, i.2.1, (i.2.2.1, i.2.1 ++ i.2.1 ++ i.2.1), i.2.2.2)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskedCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape output from the padded inverse-CRT grid

For each valid generated box, a common program rebuilds the mask, discards the
padding cells, rounds the valid coefficients, propagates carries, and emits the
complete plain bit string. The incoming grid is in the order returned by the
inverse CRT permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
noncomputable section

/-- Payload of a given natural coefficient before the inverse routing pass. -/
noncomputable def atResidue {k : ℕ} {A : Type} (hv : ValidDirectory k) (v : Fin (2^k) → A) :
    Fin (directoryVolume k) → A :=
  letI := BoxFin.modulus_neZero hv
  letI : NeZero (directoryVolume k) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (BoxFin.modulus _ i)⟩
  v ∘ BoxFin.residueSlot hv

open DigitPacking

end
end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordArithmetic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering digit convolution in fixed-width records

The two coordinatewise multiplies below are P192's signed encoded complex
multiplication with its actual truncating shifts. The resulting norm bound supplies the quarter-unit margin used by the
add-half-then-shift routine in `PrecisionRecovery`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable {ι : Type*} [Fintype ι]

/-- Complex records written by the pointwise product pass. -/
noncomputable def productArray {k : ℕ} (x y : ι → Record k) : ι → Record k :=
  fun i => multiply k (x i) (y i)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateReadout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Readout from the original length ruler and the inverse-routed grid

The length header is re-encoded in binary to calculate the logarithmic radix
and address widths. All four readout rulers are produced in the linear budget,
with the array parked alongside the operation. The same program then compacts
the grid and emits the exact fixed-width product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits Brief DigitPacking FixedPoint
open ResidueFourier SynchronizedPadding

noncomputable section

noncomputable def rulers (n : ℕ) : Tally × Tally × Tally × Tally :=
  (tally (addressBits n), tally n, tally (width n), tally (fractionBits (addressBits n)))

noncomputable def attachRecords (z : (Tally × Tally × Tally × Tally) × List Dusk.Pair) :=
  (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2)

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeCalls
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charged calls of the address program

Each P192 pivot issues exactly one call to the interchange of two fields at
the supplied digit width. Its query includes the new prefix, gap, and suffix
descriptors. The reindexing through the two chosen fields preserves the
physical stream order, so preparing and returning the payload involves no
implicit array permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom

variable {I J : Type} [DecidableEq J] {b n : ℕ} [NeZero b]
    {r : Regime I} {l : I → ℕ} (ord : J ≃ Fin n)
    (P G B : I → Dims.Tape) (f : I → ℕ)

noncomputable abbrev allowed {b : ℕ} (f N l : I → ℕ) (i : I) (a : Request b) :=
  a.width = f i ∧ a.rows.count = N i ∧ a.recordWidth = l i

/-- Every dimension of the recursive call is inherited from the three
spectator tapes or is one of the newly exposed radix digits. -/
noncomputable def inherited (b : ℕ) (P G B : Dims.Tape) (a : Request b) : Prop :=
  ∀ k ∈ a.before ++ a.between ++ a.after_, k = b ∨ k ∈ P ++ G ++ B

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading and bounding the recursive interchange descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Staff

variable {I : Type} {b : ℕ}

/-- Use the literal request header as the descriptor channel, including when
the input index restricts the set of admissible requests. -/
noncomputable def regime (xs : I → Request b) : Regime I where
  header i := (xs i).header
  scale i := (xs i).header.count
  gauge := Dom.base _

theorem admissible_inherited {P G B : Tape} {a : Request b}
    (hb : 2 ≤ b) (ok : ∀ d ∈ P ++ G ++ B, 2 ≤ d ∧ d ≤ b)
    (selected : inherited b P G B a) : Admissible a := by
  intro d h
  rcases selected _ h with rfl | hd
  · exact ⟨hb, le_rfl⟩
  · exact ok _ hd

variable (xs : I → Request b)

noncomputable abbrev headAfter (n : ℕ) (a : Request b) :=
  [] ++ (Rack (field b (lanes n a.width)) n ++ field b (tail n a.width))
noncomputable abbrev tailBefore (n : ℕ) (a : Request b) :=
  field b 1 ++ (Rack (field b (lanes n a.width)) n ++ [])

/-- The number of base-two address digits that can be charged to the row count. -/
noncomputable abbrev digits (a : Request b) :=
  a.before.length + (a.width + (a.between.length + (a.width + a.after_.length)))

theorem pow_digits_le (a : Request b) (hb : 2 ≤ b) (ok : Admissible a) :
    2 ^ a.digits ≤ a.rows.count := by
  have sp : solid a.before := fun d h => (ok _ (by simp [h])).1
  have sg : solid a.between := fun d h => (ok _ (by simp [h])).1
  have sb : solid a.after_ := fun d h => (ok _ (by simp [h])).1
  change _ ≤ ((layout a.before).cart ((line b a.width).cart
    ((layout a.between).cart ((line b a.width).cart (layout a.after_))))).count
  have hline : room (field b a.width) = b ^ a.width :=
    (space (field b a.width)).symm.trans (lineSize b a.width)
  simp only [digits, pow_add, Series.count_cart, space, hline]
  exact Nat.mul_le_mul (room_lower _ sp) (Nat.mul_le_mul (Nat.pow_le_pow_left hb _)
    (Nat.mul_le_mul (room_lower _ sg) (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (room_lower _ sb))))

theorem header_count_le (a : Request b) (ok : Admissible a) :
    a.header.count ≤ (2*b+8) * (a.digits+1) := by
  have hp := Stair.entry_size a.before (p:=b) fun d h => (ok d (by simp [h])).2
  have hg := Stair.entry_size a.between (p:=b) fun d h => (ok d (by simp [h])).2
  have hs := Stair.entry_size a.after_ (p:=b) fun d h => (ok d (by simp [h])).2
  change size (_,_,_,_) ≤ _
  simp only [size_prod, size_tally, tally_length, digits, Nat.mul_add, Nat.add_mul] at *
  omega

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFatRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing the literal recursive interchange on sufficiently wide records

The local program is first compiled on *all* admissible internal requests.
Only after it supplies its polynomial degree do we restrict the recursive
job to a domain closed under the actual children in that program's ledger.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom

variable {b : ℕ}

noncomputable def stepAccount (valid : Request b → Prop) (n : ℕ) (θ : ℝ)
    (a : Request b) (l : List (Request b)) :=
  (∀ y ∈ l, valid y ∧ y.width = lanes n a.width ∧ y.recordWidth = a.recordWidth ∧
    y.rows.count ≤ a.rows.count) ∧
  (l.map (fun y => (y.rows.count : ℝ))).sum ≤ θ * a.rows.count

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeCenterThick
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting the recursive center on thick requests

Compile the center on all internal requests, then use its local degree to
select the record thickness. Both child ledgers retain their order and
multiplicity under the admissible thick-request encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom NearSquareRoot.Space NearSquareRoot.InterchangeSpace

variable {b : ℕ}

noncomputable abbrev thickJob (valid : Request b → Prop) (k : ℕ) : Job (ThickRequest valid k) :=
  ⟨fun x => (job b).issue x.val, fun x => (job b).reply x.val⟩

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The recursive request of a spectral coordinate pass

A view of the two chosen fields exposes the ordinary two-field input to the
recursive interchange. Its prefix, gap and suffix are computed from the parent
header, while the view preserves the byte order of the original row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralRequest

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress

variable {I J : Type} [DecidableEq J] {b n : ℕ}
    (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f : I → ℕ) (j : J)

noncomputable abbrev axis (i : I) :=
  twoStops ord (false,j) (true,j) (Or.inl ⟨rfl,rfl⟩)
    (p:=b) (j:=f i) (P:=P i) (G:=G i) (B:=B i)

noncomputable def child (l : I → ℕ)
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (i : I) : Request b where
  before := preamble ord (P i) (G i) (field b (f i)) (false,j)
  between := silence ord (G i) (field b (f i)) (false,j) (true,j)
  after_ := appendix ord (G i) (B i) (field b (f i)) (true,j)
  width := f i
  recordWidth := l i
  contents := v i ∘ (axis ord P G B f j i).view.cast.symm

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeMixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining the small-row and full-volume child ledgers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I J : Type} {b n : ℕ} {r : Regime I} {l : I → ℕ}

/-- The exact row geometry and number of calls in one of the two phases. -/
noncomputable def Phase (valid : I → Request b → Prop) (N : I → ℕ) (limit : ℕ)
    (i : I) (calls : List (Request b)) : Prop :=
  calls.length ≤ limit ∧ ∀ a ∈ calls, valid i a ∧ a.rows.count = N i

/-- The recurrence uses all calls with their actual row counts, including any repetitions. -/
noncomputable def Mixed (valid : I → Request b → Prop) (N : I → ℕ) (cost : ℝ)
    (i : I) (calls : List (Request b)) : Prop :=
  (∀ a ∈ calls, valid i a ∧ a.rows.count ≤ N i) ∧
    (calls.map fun a => (a.rows.count : ℝ)).sum ≤ cost * N i

end InterchangeFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.part_len _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

open IntegerMultiplication.Port

variable {b n : ℕ}

theorem encode_decode (o : Op) (h : Valid b n o) : encode (decode o h) = o := by
  rcases o with ⟨t,⟨sa,ia⟩,⟨sk,ik⟩,neg,u,d⟩
  have shape := h.2.2
  dsimp only [tag, target, source, negative, numerator, denominator, UnitFields, ZeroFields] at shape
  rcases shape with hw | hg | hp
  · rcases hw with ⟨rfl,he,_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  · rcases hg with ⟨rfl,hz | hu⟩
    · rcases hz with ⟨rfl,rfl,rfl⟩
      rfl
    · simp [decode, encode, hu.1, spanOf, eraseSpot]
  · rcases hp with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

theorem encode_decodeWord (w : Word) (h : admissible b n w = true) :
    (decodeWord w h).map encode = w := by
  simpa only [decodeWord, List.map_map, Function.comp_def, encode_decode] using
    (List.attach_map_subtype_val w)

theorem legal_decodeWord (w : Word) (h : admissible b n w = true) :
    ∀ t ∈ decodeWord w h, t.legal Fin.val := by
  apply (admissible_encode_iff _).mp
  rwa [encode_decodeWord]

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePivotBatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a full-volume pivot schedule

The schedule stored beside the one live stream consists only of child headers.
The same stream is the child's physical input before a pivot and is already in
the required enclosing order on return.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom NearSquareRoot.InterchangeBatch

namespace Request

noncomputable abbrev payload {b : ℕ} (a : Request b) := stripe a.rows a.contents

end Request

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRepairPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact batch swap on the native records of a compiled frame

The selected minor, finite alphabets and spectral lookup table are chosen
independently of the field width and the three spectator tapes. The equality
holds on every native record, including its two banks of reserve coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.RepairSchedule

open IntegerMultiplication IntegerMultiplication.Port IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeSlots InterchangeSpectralFibre SwapRepair SwapSpectrum Support RectangleAtlas

variable {K L B H : Type} [Field K] [DecidableEq L] [Fintype L] [Fintype B] [Fintype H]
  {rect : B → Rectangle L} {a m b : ℕ} [NeZero b] {A : RectangleAtlas rect a}

noncomputable def mainSlots (a m : ℕ) : Fin m ↪ Fin (a+m+a) :=
  ⟨mainRank a, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

end Interchange.RepairSchedule

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOuterReserves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two full-volume reserve strips surrounding the main spectral swap

For each of the first and last `a` ranks, exchange that rank between the two
wings. All `m` middle ranks stay fixed. Combined with the batched spectral
swap on precisely those middle ranks, this exchanges both complete wings.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OuterReserves

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom InterchangeSlots InterchangeAddress InterchangeSpectralRequest

noncomputable abbrev main := Interchange.RepairSchedule.mainSlots

noncomputable def mask {J T : Type} [DecidableEq J] {P G B : Dims.Tape} (ranks : List J)
    (x : Keys P G B J T) : Keys P G B J T :=
  (x.1,fun k => if k ∈ ranks then x.2.2.2.1 k else x.2.1 k,x.2.2.1,
    fun k => if k ∈ ranks then x.2.1 k else x.2.2.2.1 k,x.2.2.2.2)

noncomputable abbrev swapOuter {a m : ℕ} {P G B : Dims.Tape} {T : Type} (x : Keys P G B (Slots a m) T) :=
  mask (ranks a m) x

end OuterReserves

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNativeRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable masked rows for the two native affine instructions

The masks consumed by the color-routing loop are the output of the physical
binary inspector on two projected field words. A width uses its own field for
both projections. A shear uses the earlier control and the later address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Bits IntegerMultiplication.Carry
  InterchangeAffineMask InterchangeROMColors

variable {X : Type} {s : Series X} {P G S : Tape} {p f : ℕ} [NeZero p]

/-- The optional initial physical mirror combines with the strictly increasing
carry-lane permutation to give the full signed width. -/
noncomputable def signedSource (neg : Bool) (e : Slot s P (line p f) S) (v : X → Tree) : X → Tree :=
  if neg then v ∘ (e.tune mirror).symm else v

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressDescriptor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a complete affine routing header

A literal specifies two field positions, the forward and backward affine
rows and the catalog of carry pairs. From this literal and the current layout
header one polynomial-time program makes all source/destination comparison
descriptors in physical order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip AffineAddress
namespace Affine

/-- There are fixed commands and exponents for every affine mask catalog.
All three term sizes are explicit: the literal setup, the descriptor header
generation, and the sum of independent comparison and stable routing prices. -/
theorem controller {power : Tally × Tally → Word} (hp : Poly power) :
    ∃ (core : Cmd) (K d e : ℕ), ∀ (x : Input power) env deck,
      Fits env (compile core x.static) (pile 0 (input x) deck) (pile 0 x.rows.answer deck)
        (K * ((size x.static + (input x).count + 1) +
          (size (x.static,x.layout)+1)^e +
          BankInput.total tag (Comparison.budget d) x.toBankInput + 1)) := by
  obtain ⟨d,each⟩ := Comparison.program
  obtain ⟨u,⟨e,C,pc⟩,headers⟩ := build_poly hp
  let start (x : Input power) := (x.static,(x.layout,x.rows.source.map Prod.snd))
  have sw := shuffle.on start
  have head := (headers.on (fun x : Input power => (x.static,x.layout))).left
    (fun x => send (x.rows.source.map Prod.snd))
  have arranged := (sw.compose head).conform (fun _ => rfl) (fun _ => rfl)
    (fun x => congrArg (fun t => Tree.fork t (send (x.rows.source.map Prod.snd))) x.describes)
  have move := (BankInput.program tag (Comparison.budget d) each).on
    (@Input.toBankInput power)
  obtain ⟨core,D,run⟩ := arranged.compose move
  refine ⟨core,5 + D*(C+1) + 6,d,e,?_⟩
  intro x env deck
  have push := Task.fits_prepare 0 (send x.static) env (pile 0 (input x) deck)
  have pair := fits_pack (send x.static) (input x) deck 0 env
  have all := push.join (pair.join (run x env deck))
  refine all.mono ?_
  have h := pc (x.static,x.layout)
  let a := size x.static + (input x).count + 1
  let b := (size (x.static,x.layout)+1)^e
  let r := BankInput.total tag (Comparison.budget d) x.toBankInput
  have hs : size (start x) = a := rfl
  have hu : u (x.static,x.layout) ≤ C*b := h
  change 5*size x.static + (1+D*((size (start x)+u (x.static,x.layout))+r+1)+2)+2 ≤
    (5+D*(C+1)+6)*(a+b+r+1)
  rw [hs]
  have lo : size x.static ≤ a := by dsimp only [a]; omega
  have bound : a + u (x.static,x.layout) +r+1 ≤ (C+1)*(a+b+r+1) := by
    rw [Nat.add_mul,Nat.one_mul]
    have q := Nat.mul_le_mul_left C (show b ≤ a+b+r+1 by omega)
    omega
  have endBound := Nat.mul_le_mul_left D bound
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

end Affine
end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineStatic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective ROM generation of affine coefficients and carry classes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  GeneratorSyntax InterchangeROMAddress

noncomputable abbrev Static := (Row Word × Row Word) × List (Class Word)

/-- Static geometry and carry classes are independent of the live
address width. The modulus is supplied by the runtime header program. -/
noncomputable def template (A B : Row ℕ) : Static :=
  ((encoded A,encoded B),(colors A B).map fun k => (born k.1,born k.2))

noncomputable def rowWeight (A : Row ℕ) := A.1+A.2.1+A.2.2

noncomputable def edge (a : Row ℕ) := a.1+a.2.1+a.2.2+1

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective affine controls on one native interchange layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

noncomputable def core : Cmd := (controller InterchangeAffineMask.modulus_poly).choose

noncomputable def time (K d e : ℕ) (x : Input InterchangeAffineMask.modulus) :=
  K * ((size x.static + (input x).count + 1) + (size (x.static,x.layout)+1)^e +
    BankInput.total tag (Comparison.budget d) x.toBankInput + 1)

noncomputable def spec {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b : ℕ) (x y : Spot J) (A B : InterchangeAffineMask.Row ℕ) : Template :=
  ((location ord b x,location ord b y),InterchangeAffineMask.template A B)

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The affine controller's full-stream bound

The catalog length is a template constant. The only live-size term multiplied
by the volume of addresses is polynomial in the compact layout header and the
literal template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom Space AffineAddress

noncomputable abbrev Active := Input InterchangeAffineMask.modulus
noncomputable abbrev recordVolume (x : Active) :=
  size (x.rows.source.map Prod.snd) + size (x.rows.target.map Prod.snd) + 1
noncomputable abbrev shapeVolume (t : Template × Header) := size (build InterchangeAffineMask.modulus t)

noncomputable def overhead (d e : ℕ) (t : Template × Header) :=
  (size t+1) + (size t+1)^e + shapeVolume t + 2*localPrice d (shapeVolume t) + 1

noncomputable abbrev work (C j N : ℕ) (x : Active) :=
  (x.rows.colors.length+1) * (recordVolume x + (N+1)*(C*(size (x.static,x.layout)+1)^j))

noncomputable def Priced (N d : ℕ) (x : Active) : Prop :=
  let H := shapeVolume (x.static,x.layout)
  BankInput.total tag (Comparison.budget d) x.toBankInput ≤
    (x.rows.colors.length+1) * (H + 2*((N+1)*localPrice d H) +
      size (x.rows.source.map Prod.snd) + size (x.rows.target.map Prod.snd) + 1)

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The standalone signed affine width command on native packed records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

/-- A single sign bit in the template controls whether to mirror the
original stream and restore its header before routing the carry lanes. -/
noncomputable def widthCommand (neg : Bool) (slot : Location) (static : Template) : Cmd :=
  bif neg then (restoring (InterchangeROMMirror.compiled slot)).join (compile core static)
  else compile core static

noncomputable def numericWidth (p n : ℕ) (s : Bool × ℕ) (neg : Bool) (top down : ℕ) : Cmd :=
  let l := InterchangeROMMirror.numericLocation p n s
  let ab := InterchangeAffineMask.widthRows neg top down
  widthCommand neg l ((l,l),InterchangeAffineMask.template ab.1 ab.2)

noncomputable def mirrorUsage (K d C : ℕ) (place : Location) (h : Header) (stream : Tree) (cells : ℕ) : Usage :=
  let t := InterchangeROMMirror.projectTime K d place h
  let u := C*((Tree.fork (send (projection (place,h))) stream).count + cells + 1)
  ⟨t+u+2, max ((Tree.fork (send h) stream).count+t) u, max (t+1) u⟩

noncomputable def positiveUsage (K d e : ℕ) (x : Input InterchangeAffineMask.modulus) : Usage :=
  let t := time K d e x
  ⟨t,(input x).count+t,t⟩

/-- Exact clocks and peak allowances compose only the phases used by the
selected sign. `z` is the stream after the optional mirror. -/
noncomputable def widthUsage (neg : Bool) (h x z : Tree) (m lane : Usage) : Usage :=
  bif neg then joinUsage (restoreUsage h x z m) lane else lane

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressGather
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a signed gather instruction from its literal and live header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom Space

noncomputable def scanPrice (M C j classes : ℕ) (descriptor : Template) (h : Header) (N : ℕ)
    (source target : Tree) :=
  M*(classes+1)*(source.count+target.count+1 + (N+1)*(C*(size (descriptor,h)+1)^j))

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidthClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full-stream bound for the signed width compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom Space AffineAddress InterchangeROMAddress

noncomputable def mirrorHeader (K d : ℕ) (t : Template × Header) : ℕ :=
  size t.2 + size (projection (t.1.1.1,t.2)) + InterchangeROMMirror.projectTime K d t.1.1.1 t.2 + 1

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressOpcode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatch for each operation in a numerical movement program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom CommonRegisters RegisterWitness GeneratorSyntax
  InterchangeROMAddress
open InterchangeAffineMask (gatherRows)
/-- The header generator of recursive pivot batches is fixed once. -/
noncomputable def pivotCore : Cmd := exists_core.choose

noncomputable def numericGather (b n : ℕ) (tgt src : Bool × ℕ)
    (neg : Bool) (top down : ℕ) : Cmd :=
  let A := gatherRows neg top down
  Affine.compile Affine.core
    ((InterchangeROMMirror.numericLocation b n src, InterchangeROMMirror.numericLocation b n tgt),
      InterchangeAffineMask.template A.1 A.2)

/-- Tags 0 and 1 select width and gather. A valid remaining tag is a pivot.
The pivot shares its recursion binder with the enclosing interchange. -/
noncomputable def dispatch (b n : ℕ) (o : Opcode.Op) : Cmd :=
  if Opcode.tag o = 0 then
    Affine.numericWidth b n (Opcode.target o) (Opcode.negative o) (Opcode.numerator o) (Opcode.denominator o)
  else if Opcode.tag o = 1 then
    numericGather b n (Opcode.target o) (Opcode.source o) (Opcode.negative o) (Opcode.numerator o) (Opcode.denominator o)
  else InterchangeROMAddress.command pivotCore (numericSpec b n [((Opcode.target o).2,(Opcode.source o).2)])

@[simp] theorem dispatch_width {n b : ℕ} (j : Spot (Fin n)) (a : Span b) :
    dispatch b n (Opcode.encode (.width j a)) =
      Affine.numericWidth b n (Opcode.eraseSpot j) a.neg a.top.count a.down.count := rfl

@[simp] theorem dispatch_gather {n b : ℕ} (x y : Spot (Fin n)) (a : Pinpoint b) :
    dispatch b n (Opcode.encode (.gather x y a)) =
      Affine.compile Affine.core (Affine.spec (Equiv.refl (Fin n)) b y x
        (InterchangeAffineMask.pinRows a).1 (InterchangeAffineMask.pinRows a).2) := by
  cases a <;> rfl

@[simp] theorem dispatch_pivot {b n : ℕ} (x y : Fin n) :
    dispatch b n (Opcode.encode (b:=b) (.pivot x y)) =
      InterchangeROMAddress.command pivotCore (metadata b (Equiv.refl _) [(x,y)]) := rfl

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressPivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual singleton callback for a numerical pivot -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic InterchangeROMAddress InterchangeAddress InterchangeBatch
  InterchangeSpace Space

noncomputable def pivotPrice (K e : ℕ) (spec : Spec) (h : Header) (source answer : Tree) :=
  K*(size (spec,h)+1)^e + source.count + answer.count

noncomputable def pivotLocal (K d : ℕ) (p : Spec × Header) :=
  headerTime p.1 p.2 K d + 120*(size (plan p)+1) + size p.2 + 10

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMajorant
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Freezing mixed-word routing prices at template generation time -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port InterchangeROMAddress
  InterchangeAffineMask KernelComputableAddress

noncomputable def geometry (j : ℕ) (h : Header) (N : ℕ) (source dest : Tree) :=
  source.count + dest.count + 1 + (N+1)*(size h+1)^j

noncomputable def affineRows (gather : Bool) (o : Opcode.Op) :=
  let coeff := bif gather then gatherRows else widthRows
  coeff (Opcode.negative o) (Opcode.numerator o) (Opcode.denominator o)

noncomputable def affineLiteral (b n : ℕ) (gather : Bool) (o : Opcode.Op) : Affine.Template :=
  let s := InterchangeROMMirror.numericLocation b n
  let rows := affineRows gather o
  ((s (bif gather then Opcode.source o else Opcode.target o),s (Opcode.target o)),template rows.1 rows.2)

@[simp] theorem width_literal {b n : ℕ} (x : Spot (Fin n)) (a : Span b) :
    affineLiteral b n false (Opcode.encode (.width x a)) =
      Affine.spec (Equiv.refl _) b x x (widthRows a.neg a.top.count a.down.count).1
        (widthRows a.neg a.top.count a.down.count).2 := rfl

@[simp] theorem gather_literal {b n : ℕ} (x y : Spot (Fin n)) (a : Pinpoint b) :
    affineLiteral b n true (Opcode.encode (.gather x y a)) =
      Affine.spec (Equiv.refl _) b y x (pinRows a).1 (pinRows a).2 := by cases a <;> rfl

@[simp] theorem pivot_literal {b n : ℕ} (x y : Fin n) :
    pivotLiteral b n (Opcode.encode (b:=b) (.pivot x y)) = metadata b (Equiv.refl _) [(x,y)] := rfl

@[simp] theorem width_rows {b n : ℕ} (x : Spot (Fin n)) (a : Span b) :
    affineRows false (Opcode.encode (.width x a)) = widthRows a.neg a.top.count a.down.count := rfl

@[simp] theorem gather_rows {b n : ℕ} (x y : Spot (Fin n)) (a : Pinpoint b) :
    affineRows true (Opcode.encode (.gather x y a)) = pinRows a := by cases a <;> rfl

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open recursive semantics of every generated address opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom IntegerMultiplication.Adic
  IntegerMultiplication.Port InterchangeROMAddress InterchangeAddress InterchangeROMSequence

noncomputable def scan (c : Factors) (b n : ℕ) (s t : Bool × ℕ) (ab : InterchangeAffineMask.Row ℕ × InterchangeAffineMask.Row ℕ)
    (h : Header) (N : ℕ) (src dst : Tree) : ℕ :=
  let spec := ((InterchangeROMMirror.numericLocation b n s,InterchangeROMMirror.numericLocation b n t),
    InterchangeAffineMask.template ab.1 ab.2)
  Affine.scanPrice c.coefficient c.scale c.degree (InterchangeAffineMask.colors ab.1 ab.2).length
    spec h N src dst

noncomputable def cost (c : Clocks) (b n : ℕ) (o : Opcode.Op) (h : Header) (N : ℕ) (src dst : Tree) : ℕ :=
  if Opcode.tag o = 0 then scan c.width b n (Opcode.target o) (Opcode.target o)
    (InterchangeAffineMask.widthRows (Opcode.negative o) (Opcode.numerator o) (Opcode.denominator o)) h N src dst
  else if Opcode.tag o = 1 then scan c.gather b n (Opcode.source o) (Opcode.target o)
    (InterchangeAffineMask.gatherRows (Opcode.negative o) (Opcode.numerator o) (Opcode.denominator o)) h N src dst
  else pivotPrice c.pivotSize c.pivotDegree (numericSpec b n [((Opcode.target o).2,(Opcode.source o).2)]) h src dst

noncomputable def Valid {b : ℕ} (f N l : ℕ) (P G S : Tape) (good : Tree → Prop) (q : Request b) : Prop :=
  (q.width=f ∧ q.rows.count=N ∧ q.recordWidth=l) ∧ (∀ z, good (q.contents z)) ∧ inherited b P G S q

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLegalWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native interpretation and pivot price of a literal address word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  NearSquareRoot.InterchangeBatch NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeAddress

variable {b n : ℕ} [NeZero b] (ord : Fin n ≃ Fin n) (P G B : Tape) (f : ℕ)

noncomputable def advance (o : Legal (b:=b) ord) (e : Equiv.Perm (Key (b:=b) (n:=n) P G B f)) :=
  e.trans (reflect ord o.val o.property P G B f)

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One effective physical program for a finite word of movements -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress
  InterchangeSpace GeneratorSyntax

noncomputable def word (b n : ℕ) (ops : Opcode.Word) : Cmd :=
  InterchangeROMSequence.command (dispatch b n) ops

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native batch-frame calls to the compiled bank and unbank commands

The prefix view identifies a leading digit with the final coordinate of the
native prefix tape. It preserves the order of every record in each wing.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims

variable {I J : Type} {n b W : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

noncomputable abbrev nativeRuler (k : ℕ) (i : I) :=
  ruler (BatchFrame.outer P i) (Series.natural k) (BatchFrame.tail (b:=b) ord G B f i)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMExpose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Leading and trailing endpoint requests for the parameter-uniform frame prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMExpose

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeFrame

structure Input where
  b : ℕ
  n : ℕ
  req : Request b
  radix : 2 ≤ b
  slots : 0 < n
  inside : n < req.width
  valid : req.Admissible

variable (i : Input)

noncomputable abbrev ord := Equiv.refl (Fin i.n)
noncomputable abbrev f := Request.lanes i.n i.req.width
noncomputable abbrev rem := Request.tail i.n i.req.width
noncomputable abbrev mesh := expanded (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_
noncomputable abbrev whole := parent (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_

theorem width_split : i.req.width = width (n:=i.n) 1 (f i) (rem i) :=
  Request.width_eq (i.slots.trans i.inside) _

noncomputable def home : Adopt (mesh i) i.req.rows :=
  (whole i).thenDo (Request.widthView i.req.before i.req.between i.req.after_ (width_split i).symm)

noncomputable abbrev leadView := (leadingAxis (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_).view
noncomputable abbrev tailView := (trailingAxis (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_).view
noncomputable abbrev centerView := (axis (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_).view
noncomputable abbrev leadMap := leading (J:=Fin i.n) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_
noncomputable abbrev tailMap := trailing (J:=Fin i.n) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_

noncomputable abbrev initial := i.req.contents ∘ (home i).cast

noncomputable def leadRequest : Request i.b where
  before := i.req.before ++ []
  between := Request.headAfter i.n i.req ++ (i.req.between ++ [])
  after_ := Request.headAfter i.n i.req ++ i.req.after_
  width := 1
  recordWidth := i.req.recordWidth
  contents := initial i ∘ (leadView i).cast.symm

noncomputable def tailRequest : Request i.b where
  before := i.req.before ++ Request.tailBefore i.n i.req
  between := [] ++ (i.req.between ++ Request.tailBefore i.n i.req)
  after_ := [] ++ i.req.after_
  width := rem i
  recordWidth := i.req.recordWidth
  contents := initial i ∘ leadMap i ∘ (tailView i).cast.symm

noncomputable abbrev centerRows := arrays (ord i) (line i.b (f i))
  (pre i.b 1 i.req.before) (gap i.b 1 (rem i) i.req.between) (post i.b (rem i) i.req.after_)
noncomputable abbrev centerValues := initial i ∘ leadMap i ∘ tailMap i ∘ (centerView i).cast.symm
noncomputable abbrev centerPayload := stripe (centerRows i) (centerValues i)

noncomputable abbrev template : InterchangeROMFrame.Input :=
  ((tally i.b,tally i.n),InterchangeROMAddress.header i.req.width i.req.before i.req.between i.req.after_)

noncomputable abbrev centerHeader : InterchangeROMAddress.Header :=
  InterchangeROMAddress.header (f i) (pre i.b 1 i.req.before)
    (gap i.b 1 (rem i) i.req.between) (post i.b (rem i) i.req.after_)

theorem row_counts : (leadRequest i).rows.count = i.req.rows.count ∧
    (tailRequest i).rows.count = i.req.rows.count ∧ (centerRows i).count = i.req.rows.count :=
  ⟨(leadView i).cost.symm.trans (home i).cost, (tailView i).cost.symm.trans (home i).cost,
   (centerView i).cost.symm.trans (home i).cost⟩

theorem admissible : (leadRequest i).Admissible ∧ (tailRequest i).Admissible := by
  have branch (h : ℕ) : ∀ k ∈ field i.b h, 2 ≤ k ∧ k ≤ i.b := ivory i.radix
  have head : ∀ k ∈ Request.headAfter i.n i.req, 2 ≤ k ∧ k ≤ i.b := by
    simp only [Request.headAfter,List.nil_append,rack_eq,List.forall_mem_append]
    exact ⟨branch _,branch _⟩
  have last : ∀ k ∈ Request.tailBefore i.n i.req, 2 ≤ k ∧ k ≤ i.b := by
    simp only [Request.tailBefore,List.append_nil,rack_eq,List.forall_mem_append]
    exact ⟨branch _,branch _⟩
  have old := i.valid
  simp only [Request.Admissible, List.forall_mem_append] at old
  simp only [Request.Admissible,leadRequest,tailRequest,List.nil_append,List.append_nil,
    List.forall_mem_append]
  simp only [Request.headAfter,Request.tailBefore,List.nil_append,List.append_nil,List.forall_mem_append] at head last
  tauto

noncomputable abbrev descriptor {b : ℕ} (a : Request b) :=
  (tally b, InterchangeROMAddress.header a.width a.before a.between a.after_)

end InterchangeROMExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankRulersCount
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three unary rulers for batching a split interchange request -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankRulers

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeFrame
  NearSquareRoot.InterchangeROMExpose

variable (i : Input)

noncomputable abbrev prefixFactor := room i.req.before
noncomputable abbrev centerGap := gap i.b 1 (rem i) i.req.between
noncomputable abbrev centerSuffix := post i.b (rem i) i.req.after_
noncomputable abbrev tailFactors := Rack (field i.b (f i)) i.n ++ centerGap i ++
  Rack (field i.b (f i)) i.n ++ centerSuffix i
noncomputable abbrev tailFactor := room (tailFactors i)

theorem prefix_solid : solid i.req.before := fun d hd =>
  (i.valid d (by simp [hd])).1

theorem tailFactors_solid : solid (tailFactors i) := by
  have hb (k : ℕ) : solid (field i.b k) := fun d hd => (ivory i.radix d hd).1
  have hg : solid i.req.between := fun d hd => (i.valid d (by simp [hd])).1
  have hs : solid i.req.after_ := fun d hd => (i.valid d (by simp [hd])).1
  simp [tailFactors,centerGap,centerSuffix,InterchangeFrame.gap,InterchangeFrame.post,rack_eq,hb,hg,hs]

theorem tailFactor_eq : tailFactor i =
    (BatchFrame.tail (b:=i.b) (ord i) (fun _:Unit => centerGap i)
      (fun _ => centerSuffix i) (fun _ => f i) ()).count := by
  have e := (undye (line i.b (f i)) (ord i) (Adopt.same _)).cost
  rw [space] at e
  simp only [tailFactor,tailFactors,room_cat,BatchFrame.tail,Series.count_cart,space,e]
  ac_rfl

theorem rows_eq : i.req.rows.count = prefixFactor i * i.b * tailFactor i := by
  rw [← (row_counts i).2.2, tailFactor_eq]
  change ((layout (pre i.b 1 i.req.before)).cart _).count = _
  rw [Series.count_cart,space,room_cat]
  have ef : room (field i.b 1) = i.b := by simp [field]
  rw [ef]

theorem prefixFactor_le : prefixFactor i ≤ i.req.rows.count := by
  rw [rows_eq]
  have b := i.radix
  have t := wide _ (tailFactors_solid i)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega))
    (Nat.le_mul_of_pos_right _ t)

theorem tailFactor_le : tailFactor i ≤ i.req.rows.count := by
  rw [rows_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (wide _ (prefix_solid i)) (by have := i.radix; omega))

end InterchangeROMBankRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankRulersPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the compact dimensions of a center-stage bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankRulers

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Staff NearSquareRoot.InterchangeROMAddress

noncomputable abbrev Raw := (Tally × Tally × Tally) × Header
noncomputable abbrev Support := Tally × Tally × Header

noncomputable def uncons {A : Type} (l : List A) := (cutLists (tally 1,l)).2

@[fun_prop] theorem uncons_easy {A : Type} [Codec A] : Easy (uncons (A:=A)) :=
  (easy_cut (show Easy (fun l : List A => (tally 1,l)) from by fun_prop)).sndCompose

noncomputable def before (x : Raw) := (uncons x.2.2.1.reverse).reverse

@[fun_prop] theorem before_poly : Poly before := by
  apply Easy.poly
  unfold before
  fun_prop

noncomputable def group (x : Raw) := (quot (uncons (x.1.2.1 ++ x.1.1),x.1.1)).1

theorem glue {X A : Type} [Codec X] [Codec A] {f g : X → List A}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x ++ g x) :=
  (hf.pair hg).compose Easy.append.poly

attribute [local fun_prop] glue

@[fun_prop] theorem group_poly : Poly group := by
  let cut := ((Easy.append (X:=Unit)).compose uncons_easy).poly
  have u := (show Poly (fun x : Raw => (x.1.2.1,x.1.1)) from by fun_prop).compose cut
  exact (u.pair (by fun_prop)).compose stable_q |>.fstCompose

noncomputable def rack (x : Raw) := copies (x.1.2.2,x.2.1.map fun _ => x.1.2.1)

@[fun_prop] theorem rack_poly : Poly rack := by
  have pack := (show Poly (fun x : Raw => (x.2.1,x.1.2.1)) from by fun_prop).compose
    (Packed.chamber (X:=Tally))
  exact ((by fun_prop : Poly (fun x : Raw => x.1.2.2)).pair pack).compose copies_poly

/-- Both dimension words to be expanded to tally rulers, plus the two radix
sizes and the compact layout of the grouped array. -/
noncomputable def prepare (x : Raw) : (List Tally × List Tally) × Support :=
  ((before x, rack x ++ x.2.2.2.1 ++ rack x ++ x.2.2.2.2),
    x.1.2.1,group x,x.2.1,before x ++ [group x],x.2.2.2)

@[fun_prop] theorem prepare_poly : Poly prepare := by
  unfold prepare
  fun_prop (disch := assumption)

theorem prepare_exact (W b n f : ℕ) (P G S : Tape) :
    prepare ((tally W,tally b,tally n),header f (P ++ [b]) G S) =
      ((shape P,shape (Rack (field b f) n ++ G ++ Rack (field b f) n ++ S)),
        tally b,tally (BatchRows.groups b W),header f (P ++ [BatchRows.groups b W]) G S) := by
  let x : Raw := ((tally W,tally b,tally n),header f (P ++ [b]) G S)
  have hbefore : before x = shape P := by simp [x,before,uncons,cutLists,header,shape]
  have hgroup : group x = tally (BatchRows.groups b W) := by
    change (quot (uncons (tally b ++ tally W),tally W)).1 = _
    rw [mergeTally]
    have h : uncons (tally (b+W)) = tally (b+W-1) := by simp [uncons,cutLists,tally,List.drop_replicate]
    rw [h,quot_r,BatchRows.groups,Nat.ceilDiv_eq_add_pred_div]
  have hrack : rack x = shape (Rack (field b f) n) := by
    change copies (tally n,(tally f).map fun _ => tally b) = _
    rw [shape_field,copy_shape]
  change prepare x = _
  simp only [prepare,hbefore,hgroup,hrack]
  simp [x,header,shape]

open InterchangeROMExpose in
theorem prepare_center (i : Input) (W : ℕ) :
    prepare ((tally W,tally i.b,tally i.n),centerHeader i) =
      ((shape i.req.before,shape (Rack (field i.b (f i)) i.n ++
        InterchangeFrame.gap i.b 1 (rem i) i.req.between ++ Rack (field i.b (f i)) i.n ++
        InterchangeFrame.post i.b (rem i) i.req.after_)),
        tally i.b,tally (BatchRows.groups i.b W),header (f i) (i.req.before ++ [BatchRows.groups i.b W])
          (InterchangeFrame.gap i.b 1 (rem i) i.req.between)
          (InterchangeFrame.post i.b (rem i) i.req.after_)) := prepare_exact ..

end InterchangeROMBankRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankRulersRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical expansion of the two rulers needed for center-bank packing -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankRulers

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims

noncomputable abbrev Aux := Tally × Tally × InterchangeROMAddress.Header
noncomputable abbrev Triples := (Tally × Tally × Tally) × (Tally × Tally × Tally) × InterchangeROMAddress.Header

noncomputable def finish (x : (Tally × Tally) × Aux) : Triples :=
  ((x.1.1,x.2.1,x.1.2),(x.1.1,x.2.2.1,x.1.2),x.2.2.2)

theorem finish_easy : Easy finish := by unfold finish; fun_prop

structure Rulers where
  before : Tape
  tail : Tape
  before_solid : solid before
  tail_solid : solid tail
  aux : Aux

namespace Rulers

noncomputable def source (z : Rulers) := ((shape z.before,shape z.tail),z.aux)
noncomputable def result (z : Rulers) := finish ((tally (room z.before),tally (room z.tail)),z.aux)
noncomputable def work (z : Rulers) := room z.before + room z.tail + size z.aux

/-- Expand the two solid dimension lists into unary row counts. The sum of
their volumes pays for both physical expansions and for duplicating both
unary rulers in the output cut descriptors. -/
theorem task : Task work (fun z => send z.source) (fun z => send z.result) := by
  let A := fun z : Rulers => (⟨z.before,z.before_solid⟩ : {t : Tape // solid t})
  let B := fun z : Rulers => (⟨z.tail,z.tail_solid⟩ : {t : Tape // solid t})
  have left := (unary.on A).left (fun z => send (shape z.tail))
  have right := (unary.on B).right (fun z => send (tally (room z.before)))
  have pair := (left.compose right).left (fun z => send z.aux)
  let values (z : Rulers) := ((tally (room z.before),tally (room z.tail)),z.aux)
  have join := pair.compose (finish_easy.on values)
  refine join.bound 12 ?_
  intro z
  change (room z.before + ((send (tally (room z.before))).count + room z.tail)) +
    size ((tally (room z.before),tally (room z.tail)),z.aux) + 1 ≤ _
  change (room z.before + (size (tally (room z.before)) + room z.tail)) +
    size ((tally (room z.before),tally (room z.tail)),z.aux) + 1 ≤ _
  simp only [size_prod,size_tally,tally_length,work]
  omega

end Rulers

open NearSquareRoot.Space

/-- A compact polynomial-time header pass followed by the two linear unary
expansions. The exponent applies only to the compact input. -/
theorem prepared_bounded {I A : Type} [Codec A]
    (seed : I → A) (rulers : I → Rulers) (cells : I → ℕ)
    (prep : A → (List Tally × List Tally) × Aux) (hp : Poly prep)
    (heq : ∀ i, prep (seed i) = (rulers i).source)
    (hbefore : ∀ i, room (rulers i).before ≤ cells i)
    (htail : ∀ i, room (rulers i).tail ≤ cells i) :
    ∃ d : ℕ, BoundedTask (fun i => cells i + (size (seed i)+1)^d)
      (fun i => cells i + (size (seed i)+1)^d) (fun i => send (seed i))
      (fun i => send (rulers i).result) := by
  obtain ⟨t,ht,program⟩ := hp
  let F (i : I) := size (seed i)
  have len := (show Poly prep from ⟨t,ht,program⟩).length.map seed
  have aux : Dom F (fun i => size (rulers i).aux) := len.mono (fun i => by
    rw [heq i]
    change size (rulers i).aux ≤ size ((shape (rulers i).before,shape (rulers i).tail),(rulers i).aux)
    simp only [size_prod]
    omega)
  obtain ⟨d,C,hC⟩ := ((Dom.base F).add (ht.map seed)).add aux
  have collect := (program.on seed).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (heq i))
  have run := BoundedTask.of_time (collect.compose (Rulers.task.on rulers))
  refine ⟨d,run.bound (C+2) (C+2) ?_ ?_⟩
  all_goals
    intro i
    have hb := hbefore i
    have ht' := htail i
    have h := hC i
    change size (seed i) + t (seed i) + size (rulers i).aux ≤ C*(size (seed i)+1)^d at h
    have he := Nat.mul_le_mul_left C (Nat.le_add_left ((size (seed i)+1)^d) (cells i))
    change _ ≤ (C+2)*(cells i+(size (seed i)+1)^d+1)
    simp only [Rulers.work, Nat.add_mul, Nat.mul_add, Nat.mul_one] at he ⊢
    have hsize : (send (seed i)).count = size (seed i) := rfl
    omega

end InterchangeROMBankRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical header command for the packed interchange center -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankRulers

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims NearSquareRoot.InterchangeROMExpose NearSquareRoot.Space

noncomputable abbrev input (i : Input) (W : ℕ) : Raw := ((tally W,tally i.b,tally i.n),centerHeader i)

noncomputable abbrev bankHeader (i : Input) (W : ℕ) : InterchangeROMAddress.Header :=
  InterchangeROMAddress.header (f i) (i.req.before ++ [BatchRows.groups i.b W])
    (centerGap i) (centerSuffix i)

noncomputable abbrev cutTriple (i : Input) (m : ℕ) := (tally (prefixFactor i),tally m,tally (tailFactor i))

noncomputable abbrev output (i : Input) (W : ℕ) : Triples :=
  (cutTriple i i.b,cutTriple i (BatchRows.groups i.b W),bankHeader i W)

noncomputable def work (d : ℕ) (i : Input) (W : ℕ) := i.req.rows.count + (size (input i W)+1)^d

noncomputable def rulers (i : Input) (W : ℕ) : Rulers :=
  ⟨i.req.before, tailFactors i, prefix_solid i, tailFactors_solid i,
    tally i.b,tally (BatchRows.groups i.b W),bankHeader i W⟩

/-- One program works for every physically supplied template and center, and
pays a polynomial only on their compact descriptor. -/
theorem bounded : ∃ d : ℕ, BoundedTask
    (fun z : Input × ℕ => work d z.1 z.2) (fun z => work d z.1 z.2)
    (fun z => send (input z.1 z.2)) (fun z => send (output z.1 z.2)) :=
  prepared_bounded (fun (z : Input × ℕ) => input z.1 z.2) (fun z => rulers z.1 z.2)
    (fun z => z.1.req.rows.count) prepare prepare_poly (fun z => prepare_center z.1 z.2)
    (fun z => prefixFactor_le z.1) (fun z => tailFactor_le z.1)

noncomputable def command : Cmd := bounded.choose_spec.choose

end InterchangeROMBankRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective outer command of the recursive interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code Space CommonRegisters GeneratorSyntax

noncomputable def literal (b n : ℕ) : Tree := send (tally b,tally n)

/-- Attach the template to the original request, run the common physical
prelude_ and tail-dispatch the generated stage if the center is nonempty. -/
noncomputable def node (prelude_ stage : Cmd) (b n : ℕ) : Cmd :=
  (((Task.prepare 0 (literal b n)).join (pack 0)).join prelude_).join (Space.decodeBit .pass stage)

noncomputable def controller (prelude_ stage : Cmd) (b n : ℕ) : Cmd := .tie (node prelude_ stage b n)

theorem effective_node {X : Type} [Primcodable X] (prelude_ : Cmd)
    {stage : X → Cmd} {b n : X → ℕ} (hs : Effective ltr stage) (hb : Computable b) (hn : Computable n) :
    Effective ltr (fun x => node prelude_ (stage x) (b x) (n x)) := by
  have radix : Effective ltr (fun x => Task.prepare 0 (send (tally (b x)))) :=
    PhysicalWalshCompile.effective_tally_prepare.comp hb
  have count : Effective ltr (fun x => Task.prepare 0 (send (tally (n x)))) :=
    PhysicalWalshCompile.effective_tally_prepare.comp hn
  have pair := count.join (radix.join (effective_const ltr (pack 0)))
  have choose : Effective ltr (fun x => Space.decodeBit .pass (stage x)) := by
    apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
    apply KernelEffectiveFamily.effective_splitRoot _ _ (effective_const _ _)
    intro bit
    cases bit
    · exact effective_const _ _
    · exact hs
  exact ((pair.join (effective_const ltr (pack 0))).join (effective_const ltr prelude_)).join choose

theorem effective_controller {X : Type} [Primcodable X] (prelude_ : Cmd)
    {stage : X → Cmd} {b n : X → ℕ} (hs : Effective ltr stage) (hb : Computable b) (hn : Computable n) :
    Effective ltr (fun x => controller prelude_ (stage x) (b x) (n x)) :=
  (effective_node prelude_ hs hb hn).tie

theorem node_within {R b n : ℕ} {prelude_ stage : Cmd} (hR : 0 < R)
    (hf : Within R prelude_) (hs : Within R stage) : Within R (node prelude_ stage b n) := by
  change _ ∧ _
  refine ⟨⟨⟨(RegisterWitness.prepare_within _).mpr hR,hR⟩,hf⟩,?_⟩
  apply RegisterWitness.splitRoot_within.mpr
  refine ⟨hR,trivial,trivial,?_⟩
  exact RegisterWitness.splitRoot_within.mpr ⟨hR,trivial,hs,trivial⟩

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Boolean source and destination masks for one catalog entry. -/
noncomputable def masks {b : ℕ} (a : Request b)
    (p : Fin (line b a.width).count × Fin (line b a.width).count) : List Bool × List Bool :=
  let d := line b a.width
  (a.rows.tab fun z => decide (d.index z.2.1 = p.1 ∧ d.index z.2.2.2.1 = p.2),
   a.rows.tab fun z => decide (d.index z.2.1 = p.2 ∧ d.index z.2.2.2.1 = p.1))

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the leaf mask queries in lexicographic rank order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasksBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeSpace NearSquareRoot.Space NearSquareRoot.InterchangeROMLeaf

noncomputable def cost (k : ℕ) (h : Header) := (h.2.1.length+1)^k * (size h+1)

end InterchangeROMLeafMasksBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksShape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the unary loop bounds of a leaf interchange from its shape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasksShape

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress
  NearSquareRoot.Space NearSquareRoot.InterchangeSpace

noncomputable def descriptor {b : ℕ} (x : Request b) : Header :=
  (tally b,tally x.width,shape x.before,shape x.between,shape x.after_)

/-- Include the number of rows traversed after fixing the first active digit. -/
noncomputable def rulers {b : ℕ} (x : Request b) : Tally × Tally × Tally × Tally × Tally :=
  let d := (line b x.width).count
  let g := (layout x.between).count
  let z := (layout x.after_).count
  (tally (layout x.before).count,tally d,tally g,tally z,tally (g*(d*z)))

noncomputable def cost {b : ℕ} (x : Request b) : ℕ := x.rows.count + (size (descriptor x)+1)^2

/-- One program reads the varying radix and request descriptor. The four
individual bounds and the combined suffix bound are all unary tallies. -/
theorem prepare_solid {I : Type} (b : I → ℕ) (x : (i : I) → Request (b i))
    (hb : ∀ i, 2 ≤ b i)
    (valid : ∀ i, solid (x i).before ∧ solid (x i).between ∧ solid (x i).after_) :
    BoundedTask (fun i => cost (x i)) (fun i => cost (x i))
      (fun i => .fork (send (tally (b i))) (x i).header) (fun i => send (rulers (x i))) := by
  let h (i : I) := descriptor (x i)
  let fuel (i : I) := cost (x i)
  let budget (i : I) : ℝ := (fuel i : ℝ) + 1
  let p i := (x i).before
  let f i := field (b i) (x i).width
  let g i := (x i).between
  let z i := (x i).after_
  have one : ∀ i, 1 ≤ budget i := fun i => by simp [budget]
  have hv : Volume budget (fun i => send (h i)) := by
    refine ⟨1,fun i => ?_⟩
    have H : size (h i) ≤ fuel i := by
      change size (h i) ≤ (x i).rows.count + (size (h i)+1)^2
      nlinarith [Nat.zero_le (size (h i)*size (h i))]
    change (size (h i) : ℝ) ≤ ((1:ℕ):ℝ) * budget i
    simp only [Nat.cast_one,one_mul,budget]
    exact_mod_cast H.trans (Nat.le_succ _)
  have read {T : Type} [Codec T] (get : Header → T) (easy : Easy get) :
      Carries budget (fun i => send (h i)) (fun i => send (get (h i))) :=
    Carries.func one hv get easy
  have pa := read (fun y => y.2.2.1) (by fun_prop)
  have ga := read (fun y => y.2.2.2.1) (by fun_prop)
  have za := read (fun y => y.2.2.2.2) (by fun_prop)
  let operands (i : I) := (tally (x i).width,tally (b i))
  have fw := read (fun y => (y.2.1,y.1)) (by fun_prop)
  have rep (b w : ℕ) : field b w = List.replicate w b := by
    induction w <;> simp_all [field, List.replicate_succ]
  have built : Carries budget (fun i => send (h i)) (fun i => send (shape (f i))) := by
    apply fw.sequence
    have mk := (Code.generate (X:=Tally)).on operands
    have defn (i : I) : shape (f i) = List.replicate (operands i).1.length (operands i).2 := by
      simp [f,shape,rep,operands]
    simp_rw [defn]
    apply sized mk
    intro i
    have hw : (operands i).1.length+1 ≤ size (h i)+1 := by
      simp only [h,descriptor,operands,tally_length,size_prod,size_tally]
      omega
    have hm : size (operands i).2 ≤ size (h i)+1 := by
      simp only [h,descriptor,operands,size_prod]
      omega
    exact (Nat.mul_le_mul hw hm).trans (by change _ ≤ (x i).rows.count + (size (h i)+1)^2; rw [sq]; omega)
  have actual (i : I) : (x i).rows.count = room (p i)*(room (f i)*(room (g i)*(room (f i)*room (z i)))) := by
    change ((layout (p i)).cart ((layout (f i)).cart ((layout (g i)).cart
      ((layout (f i)).cart (layout (z i)))))).count = _
    simp only [Series.count_cart,space]
  have solids (i : I) : solid (p i) ∧ solid (f i) ∧ solid (g i) ∧ solid (z i) := by
    refine ⟨(valid i).1,?_,(valid i).2.1,(valid i).2.2⟩
    intro d hd
    change d ∈ field (b i) (x i).width at hd
    rw [rep] at hd
    exact (List.eq_of_mem_replicate hd) ▸ hb i
  have fit i := counts (room (p i)) (room (f i)) (room (g i)) (room (z i))
    (wide _ (solids i).1) (wide _ (solids i).2.1) (wide _ (solids i).2.2.1) (wide _ (solids i).2.2.2)
  have cap (s : I → Tape) (ok : ∀ i, solid (s i)) (bound : ∀ i, room (s i) ≤ (x i).rows.count)
      (src : Carries budget (fun i => send (h i)) (fun i => send (shape (s i)))) :
      Carries budget (fun i => send (h i)) (fun i => send (tally (room (s i)))) :=
    src.sequence <| sized (Dims.unary.on (fun i => ⟨s i,ok i⟩))
      (fun i => (bound i).trans (Nat.le_add_right _ _))
  have pp := cap p (fun i => (solids i).1) (fun i => (actual i) ▸ (fit i).1) pa
  have ff := cap f (fun i => (solids i).2.1) (fun i => (actual i) ▸ (fit i).2.1) built
  have gg := cap g (fun i => (solids i).2.2.1) (fun i => (actual i) ▸ (fit i).2.2.1) ga
  have zz := cap z (fun i => (solids i).2.2.2) (fun i => (actual i) ▸ (fit i).2.2.2.1) za
  let tail (i : I) := g i ++ (f i ++ z i)
  let shapes (i : I) := (shape (g i),shape (f i),shape (z i))
  let append3 := fun y : List Tally × List Tally × List Tally => y.1 ++ (y.2.1 ++ y.2.2)
  have tailRead : Carries budget (fun i => send (h i)) (fun i => send (shape (tail i))) := by
    have triple : Carries budget (fun i => send (h i)) (fun i => send (shapes i)) :=
      ga.twice (built.twice za)
    have concat := triple.chain (Carries.func one triple.out append3 (by unfold append3; fun_prop))
    simpa only [shapes,tail,append3,shape,List.map_append] using concat
  have tt := cap tail (fun i => (solid_cat ..).mpr ⟨(solids i).2.2.1,
      (solid_cat ..).mpr ⟨(solids i).2.1,(solids i).2.2.2⟩⟩) (fun i => by
        simp only [actual,tail,room_cat]; exact (fit i).2.2.2.2) tailRead
  have out := carries_bounded (pp.twice (ff.twice (gg.twice (zz.twice tt))))
  have t i : ⌈budget i⌉₊ = fuel i + 1 := by
    change ⌈(fuel i : ℝ)+1⌉₊ = fuel i+1
    rw [← Nat.cast_add_one, Nat.ceil_natCast]
  have H (i : I) : ⌈budget i⌉₊+1 ≤ 2*(fuel i+1) := by rw [t]; omega
  have cmd := out.bound 2 2 H H
  apply cmd.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro i
  simp only [rulers,space,tail,room_cat,p,f,g,z,send_prod]

end InterchangeROMLeafMasksShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling all leaf masks in physical request order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasks

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom IntegerMultiplication.Adic
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress
  NearSquareRoot.InterchangeROMLeafMasksShape

/-- The radix is among the data, so the code witnesses on this domain are
uniform over exponents and scheduler configurations. -/
noncomputable abbrev Instance := {z : Sigma Request // 2 ≤ z.1 ∧ Request.Admissible z.2}

namespace Instance

noncomputable abbrev radix (s : Instance) := s.val.1
noncomputable abbrev req (s : Instance) := s.val.2
noncomputable abbrev D (s : Instance) := (line s.radix s.req.width).count
noncomputable abbrev N (s : Instance) := s.req.rows.count

noncomputable abbrev Rank (s : Instance) := Fin s.D × Fin s.D

noncomputable def desc (s : Instance) (p : Rank s) : Query := (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers s.req,tally p.1.val,tally p.2.val)

noncomputable def coords (s : Instance) (p : Rank s) : List Bool :=
  s.req.rows.tab (fun z => decide ((line s.radix s.req.width).index z.2.1 = p.1 ∧
    (line s.radix s.req.width).index z.2.2.2.1 = p.2))

noncomputable def descs (i : Instance) := (InterchangeROMLeaf.ranks i.D).tab
  fun z => (i.desc z,i.desc z.swap)

end Instance
end InterchangeROMLeafMasks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed leaf mask-bank compiler on mixed-radix request headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasks.Instance
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMLeafMasksShape

/-- Only the active field range enters the polynomial multiplying the number
of rows. Parsing the descriptor is charged once. -/
noncomputable def work (k : ℕ) (i : Instance) :=
  (i.D+1)^k*i.N + (size (descriptor i.req)+1)^2

end InterchangeROMLeafMasks.Instance

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common physical leaf command for all radix and width parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeaf

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMLeafMasks InterchangeROMLeafMasksShape

noncomputable def payload {b : ℕ} (q : Request b) := stripe q.rows q.contents

noncomputable def leafQuery {b : ℕ} (q : Request b) :=
  Tree.fork (.fork (send (tally b)) q.header) (payload q)

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local time for the shared interchange front end -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code

namespace Scale
variable {I : Type} (s : Scale I)

noncomputable def Run (q r : I → Tree) := ∃ t, s.Cost t ∧ Task t q r

end Scale
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two endpoint leaf calls in the shared physical prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress
  InterchangeROMLeafMasks

noncomputable abbrev Descr := Tally × Header
noncomputable abbrev Frames := Header × Descr × Descr

noncomputable def frames (x : InterchangeROMFrame.Input) : Frames :=
  let s := InterchangeROMFrame.split x
  (s.2.2,(x.1.1,s.2.1),(x.1.1,s.1))

namespace Internal
open InterchangeROMExpose

noncomputable def scale : Scale _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input where
  endpoint i := i.b^i.n
  header i := size (template i)
  payload i := i.req.payload.count

noncomputable def lead (i : _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input) : Instance := ⟨⟨i.b,leadRequest i⟩,i.radix,(admissible i).1⟩
noncomputable def tail (i : _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input) : Instance := ⟨⟨i.b,tailRequest i⟩,i.radix,(admissible i).2⟩

noncomputable def encoded (i : _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input) : InterchangeROMFrame.Spec × Header × Tree :=
  ((template i).1,(template i).2,i.req.payload)

noncomputable def wire (q : Frames × Tree) : Header × Descr × Descr × Tree :=
  (q.1.1,q.1.2.1,q.1.2.2,q.2)

noncomputable def internalQuery (i : _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input) := Tree.fork (send (tally i.b,tally i.n)) ((Request.job i.b).issue i.req)

end Internal
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMPrelude
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical prelude_ for every interchange template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

structure Input where
  b : ℕ
  n : ℕ
  req : Request b
  radix : 2 ≤ b
  slots : 0 < n
  valid : Request.Admissible req

namespace Input

noncomputable def template (i : Input) : InterchangeROMFrame.Input :=
  ((tally i.b,tally i.n),header i.req.width i.req.before i.req.between i.req.after_)

noncomputable def scale : Scale Input := ⟨fun i => i.b^i.n,fun i => size i.template,fun i => i.req.payload.count⟩

noncomputable def stage (i : Input) := i.n < i.req.width
noncomputable instance instDecidableStage (i : Input) : Decidable i.stage := inferInstanceAs (Decidable (i.n < i.req.width))

noncomputable def inside (i : Input) (h : i.stage) : InterchangeROMExpose.Input :=
  ⟨i.b,i.n,i.req,i.radix,i.slots,h,i.valid⟩

noncomputable def query (i : Input) := Tree.fork (InterchangeROMFrame.literal i.b i.n) ((Request.job i.b).issue i.req)

noncomputable def result (i : Input) := if h : i.stage then
  .fork (.atom true) (.fork (send (InterchangeROMExpose.centerHeader (i.inside h)))
    (InterchangeROMExpose.centerPayload (i.inside h)))
  else Tree.fork (.atom false) ((Request.job i.b).reply i.req)

noncomputable def encoded (i : Input) : InterchangeROMFrame.Spec × Header × Tree :=
  (i.template.1,i.template.2,i.req.payload)

noncomputable def tag (q : InterchangeROMFrame.Spec × Header × Tree) :=
  (InterchangeROMFrame.internal (q.1,q.2.1),q)

end Input
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursionThick
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing the literal native controller on its thick requests

First take the local polynomial bound of the selected body on all valid
requests. Its degree then selects a subtype preserved by both child lists.
Retyping those lists changes none of the physical code or recursion charges.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeROMFrame

/-- Native row mass before the local degree is absorbed by thick records. -/
noncomputable def localMass {b : ℕ} (a : Request b) (k : ℕ) :=
  a.rows.count*(a.recordWidth+(a.header.count+1)^k)

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform clock for the native interchange prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFrame
  NearSquareRoot.InterchangeROMRecursion

namespace Input

noncomputable def middle (i : Input) : Tree := if h : i.stage then
  .fork (send (InterchangeROMExpose.centerHeader (i.inside h))) (InterchangeROMExpose.centerPayload (i.inside h))
  else (Request.job i.b).reply i.req

end Input

structure Core where
  cmd : Cmd
  registers : ℕ
  degree : ℕ
  clock : ℕ
  pos : 0 < registers
  cutoff : CommonRegisters.Within registers cmd
  run (i : Input) (env : Env) (deck : Deck) : Fits env cmd (pile 0 i.query deck)
    (pile 0 i.result deck) (clock*(Input.scale.work degree i+1))
  size_bound (i : Input) : i.result.count ≤ i.query.count + clock*(Input.scale.work degree i+1)

/-- Integer majorant for local operations on one epoch. The additive setup
cost and the factor on actual payload bytes are both explicit. -/
noncomputable def rate (F : Core) (p b n : ℕ) :=
  let spec := 2*b+2*n+3
  let bytes := 2*p+7
  let growth := (b^n+1)^F.degree*bytes + (spec+2)^F.degree
  16*(spec+bytes+F.clock*(growth+1)+10)

end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStars
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal full-row reserve program

Both reserve strips use one generated pivot-header forest. At recursive
entry the parent keeps only the remaining headers and one pending return.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port
  IntegerMultiplication.Loom CommonRegisters RegisterWitness GeneratorSyntax
  InterchangeAddress InterchangeROMAddress InterchangeROMRecursion InterchangeBatch InterchangeSpace Space

noncomputable def core : Cmd := exists_core.choose
noncomputable def command (b a m : ℕ) := InterchangeROMAddress.command core (spec b a m)

noncomputable def admin (b a m : ℕ) (h : Header) (K d : ℕ) :=
  headerTime (spec b a m) h K d + 110*(size (plan (spec b a m,h))+1) + 2*a + size h + 4

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStarsNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full-volume reserve calls on the ordinary exposed request rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMAddress InterchangeROMRecursion
  InterchangeSpectralFibre InterchangeROMExpose InterchangeBatch

noncomputable abbrev frame {b : ℕ} (a m : ℕ) (q : Request b) (hb : 2≤b) (hn : 0<a+m+a)
    (hw : a+m+a < q.width) (ok : q.Admissible) : Input := ⟨b,a+m+a,q,hb,hn,hw,ok⟩

/-- The natural, unbanked center payload after the main spectral swap. -/
noncomputable abbrev afterMain {b : ℕ} (a m : ℕ) (q : Request b) (hb : 2≤b) (hn : 0<a+m+a)
    (hw : a+m+a < q.width) (ok : q.Admissible) :=
  let i := frame a m q hb hn hw ok
  stripe (centerRows i) (centerValues i ∘ swapMain (OuterReserves.main a m))

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStarsPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform polynomial for the full-volume batch prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMAddress InterchangeROMRecursion
  InterchangeROMExpose

noncomputable abbrev Config := (ℕ × ℕ) × InterchangeROMExpose.Input
noncomputable def scale (x : Config) := x.1.1+x.1.2+x.2.b+x.2.n+x.2.req.header.count

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local work of the native outer interchange stage

The bank, the main cubic swap, the inverse bank and the reserve calls may use
different polynomial degrees. Choosing their maximum does not multiply the
coefficient of any recursive call. The enclosing header moves and the three
command joins are charged as local work.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.InterchangeAddress
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeROMExpose

/-- One computable coefficient for the node's front end followed by its
actual staged body. The modulus is `p+1` and the exposed lane count is `a+m+a`. -/
noncomputable def nodeRate (F : InterchangeROMFront.Core) (A k b a m p B C U : ℕ) :=
  InterchangeROMFront.rate F (p+1) b (a+m+a) + bodyRate A k b a m p B C U

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective two-register lookup over finite tree spelling tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

/-- Check a literal prefix, restore its tape and leave the result on register one. -/
noncomputable def testStep (a : Ltr) (k : Cmd) : Cmd :=
  .look 0 fun s => if s = some a then (Prog.pop 0).join (k.join (.push 0 a)) else give 1 false

noncomputable def testWord (w : Word) : Cmd := w.foldr (fun n k => testStep (symbol n) k) (give 1 true)

noncomputable def literal (w : Word) : Cmd := w.foldr (fun n k => k.join (.push 0 (symbol n))) .pass

noncomputable def entry (v : Word × Word) (rest : Cmd) : Cmd :=
  (testWord v.1).join (splitRoot 1 (fun b => bif b then (Code.discard 0).join (literal v.2) else rest) .pass)

noncomputable def build (w : Table) := w.foldr entry .pass

noncomputable def command (t : List (Tree × Tree)) := build (encode t)

noncomputable abbrev setTape (r : Reg Ltr) (i : ℕ) (l : List Ltr) := Function.update r i l
noncomputable abbrev mark (r : Reg Ltr) (b : Bool) := setTape r 1 (.bit b :: r 1)

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTableEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computability of the finite spelling-table compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code GeneratorSyntax

noncomputable def pushFile (n : ℕ) := file ltr (Prog.push 0 (symbol n))

noncomputable def testFile (v : ℕ × File) : File :=
  lookFile 0 <| Prog.options.map fun s : Option Ltr =>
    if s.map ltr = some (ltr (symbol v.1)) then
      joinFile (file ltr (Prog.pop 0)) (joinFile v.2 (pushFile v.1))
    else file ltr (give 1 false)

/-- Numeric file for a boolean dispatch. The three continuations are already compiled. -/
noncomputable def splitFile (i : ℕ) (f t p : File) : File :=
  lookFile i <| Prog.options.map fun s : Option Ltr =>
    joinFile (file ltr (Prog.pop i))
      (match s with
      | some (.bit false) => f
      | some (.bit true) => t
      | some .node => p
      | _ => file ltr Prog.pass)

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomROM
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed arithmetic command generated from a literal table file -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space InterchangeROMTable GeneratorSyntax

/-- The literal command takes a numeric scaffold rank, output width, and an
ordered list of spelled input/output tuple pairs. -/
noncomputable def romPayload (rank m : ℕ) (bytes : SpellingTable) : Cmd :=
  let dst := Series.natural m
  alignedCommand rank dst (alignedCommand rank dst (RegisterTable.build bytes))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed execution of the five local Hermite matrices

Each input lane carries a full address stream. Every address may have a
different number of payload positions. The numeric matrix is applied to the
residue vector at every such position in one P192 program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMTable LoomRegisters CommonRegisters Space GeneratorSyntax Raw

noncomputable def matrixCommand (p r c : ℕ) (f : Raw.Mat) : Cmd :=
  underHeader (romPayload 0 r (bytes p r c f))

noncomputable def command (k : Kind) (p l w s m half : ℕ) (t : Tape) : Cmd :=
  matrixCommand p (outputs k l w s) (inputs k l w s) (matrix k p l w s m half t)

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalPayload
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected repair instruction stream on native packed payloads -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical

open Interchange StageScript Matrix SwapSpectrum
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeSlots InterchangeSpectralFibre Support RectangleAtlas CommonRegisters Space InterchangeROM

variable {R L V U D B H : Type} [Field R] [Fintype U] [Fintype V]
  [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] {r : B → Rectangle L}
  {a b m : ℕ} [NeZero b] {A : RectangleAtlas r a} {P G S : Tape} {f : ℕ}

noncomputable abbrev Positions (P G S : Tape) (a m b f : ℕ) := Keys P G S (Fin (a+m+a)) (Block b f)

noncomputable def flags (u : Positions P G S a m b f) (j : Fin m) : Bool :=
  let s := RepairSchedule.mainSlots a m
  decide ((numerical u (s j)).2 < (numerical u (s j)).1)

noncomputable def directions (back : Bool) (half : R) (x : Positions P G S a m b f → R) :
    Positions P G S a m b f → R :=
  let axes := (List.finRange m).map (RepairSchedule.mainSlots a m)
  (if back then axes.reverse else axes).foldl
    (fun v j => InterchangeSpectralRequest.advance back half j v) x

noncomputable def swapPayload (x : Bank R L (Positions P G S a m b f × D) V) :
    Bank R L (Positions P G S a m b f × D) V := fun w z =>
  x w (swapMain (RepairSchedule.mainSlots a m) z.1,z.2)

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single compiled pivot on the occupied spectral field -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress InterchangeBatch InterchangeSpace
  GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

variable {I J : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (j : J)
  (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (u : I)

noncomputable abbrev child := InterchangeSpectralRequest.child ord P G B f j l v u

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTableLanes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the three spectral inputs over packed variable-width records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMTable LoomRegisters CommonRegisters Space GeneratorSyntax

noncomputable def lookup (p half : ℕ) (inv : Bool) : Cmd :=
  romPayload 0 1 (spelledTable (table p half inv))

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled one-field spectral operation on packed ground-ring records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

noncomputable def command (mask : Cmd) (b n j p half : ℕ) (inv : Bool) : Cmd :=
  one mask Physical.Broadcast.command (pivot b n j) (SweepTable.lookup p half inv)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ)
  (payload : I → Series D) (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

noncomputable abbrev data (k : domain (J:=J) (b:=b) P G B f i) :=
  stripe (payload i) fun d => numeral (x i k d).val

noncomputable abbrev direction (k : domain (J:=J) (b:=b) P G B f i) :=
  InterchangeSpectralStep.direction (number (k.2.1 j)) (number (k.2.2.2.1 j))

noncomputable abbrev request := child ord P G B f l j (data P G B f payload p x) i

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed forward and reverse sweeps on both auxiliary check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM GeneratorSyntax InterchangeSpectralRequest InterchangeSpectralFibre

open Physical (Positions directions Allowance Bank sweep)

noncomputable def order (a m : ℕ) (inv : Bool) : List (Fin (a+m+a)) :=
  let js := (List.finRange m).map (Interchange.RepairSchedule.mainSlots a m)
  if inv then js.reverse else js

@[simp] theorem order_length (a m : ℕ) (inv : Bool) : (order a m inv).length = m := by
  cases inv <;> simp [order]

variable {p l s a m b f : ℕ} {P G S : Dims.Tape} {D : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "A" => Bool × Fin (l*s)

noncomputable def streams (x y : Bank R (Fin l) (X × D) (Fin s)) (i : A) (u : X) (d : D) : R :=
  lanes x y i (u,d)

noncomputable def packed (rows : Series X) (pay : Series D) (x : Bank R (Fin l) (X × D) (Fin s)) :=
  Physical.LocalTable.Lift.bank rows (fun _ => pay) (fun u d => (u,d)) x

noncomputable def update (inv : Bool) (half : R) (j : Fin (a+m+a)) (g : X → D → R) : X → D → R :=
  fun u d => advance inv half j (fun z => g z d) u

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry of the physical small-row bank and the full reserve ledger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeFrame NearSquareRoot.InterchangeROMExpose

noncomputable abbrev axisP (i : Input) (_ : Unit) := i.req.before
noncomputable abbrev axisG (i : Input) (_ : Unit) := gap i.b 1 (rem i) i.req.between
noncomputable abbrev axisB (i : Input) (_ : Unit) := post i.b (rem i) i.req.after_
noncomputable abbrev axisF (i : Input) (_ : Unit) := f i

noncomputable abbrev paddedRow (i : Input) {W : ℕ} (u : Fin W) :=
  BatchFrame.padded (axisP i) (axisG i) (axisB i) (axisF i) (by have := i.radix; omega : 0 < i.b)
    (fun _ : Unit => centerValues i) u ()

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native command for banking, the cubic main swap, and the outer reserve swaps
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port IntegerMultiplication.Loom
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMExpose NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical
  NearSquareRoot.InterchangeROMTable NearSquareRoot.InterchangeSpectralFibre

noncomputable abbrev key (i : Input) (W : ℕ) :=
  Keys (i.req.before ++ [BatchRows.groups i.b W]) (axisG i ()) (axisB i ()) (Fin i.n) (Block i.b (f i))

noncomputable abbrev tensor (i : Input) (p l n : ℕ) :=
  Bank (ZMod (p+1)) (Fin l) (key i (l*n) × Fin i.req.recordWidth) (Fin n)

noncomputable abbrev groupedHeader (i : Input) (W : ℕ) :=
  InterchangeROMAddress.header (f i) (i.req.before ++ [BatchRows.groups i.b W]) (axisG i ()) (axisB i ())

noncomputable abbrev permute {i : Input} {p l n : ℕ} (x : tensor i p l n) (σ : key i (l*n) → key i (l*n)) :
    tensor i p l n := fun u z k => x u (σ z.1,z.2) k

/-- The banked cubic runs underneath the original native header. The inverse
unbanking pass restores the initial row layout before any full-volume call. -/
noncomputable def stage (b a m : ℕ) (enter main leave : Cmd) :=
  ((enter.join (InterchangeROM.underHeader main)).join leave).join (InterchangeROMStars.command b a m)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted wiring for the physical row split and merge

The original center header is retained across the grouped stage. Its grouped
version goes to the cubic stage. Each endpoint regenerates its unary rulers
from the center header and the finite template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter.Wire

open IntegerMultiplication IntegerMultiplication.Code KernelEffectiveFamily GeneratorSyntax
  CommonRegisters InterchangeROM Space Filter

theorem dup_easy : Easy duplicate := by unfold duplicate; fun_prop
theorem enter_easy : Easy entering := by unfold entering; fun_prop
theorem leave_easy : Easy leaving := by unfold leaving; fun_prop

noncomputable def template (W b n : ℕ) := send (tally W,tally b,tally n)

noncomputable def getRulers (W b n : ℕ) (rulers : Cmd) :=
  ((Task.prepare 0 (template W b n)).join (pack 0)).join rulers

noncomputable def prefixCmd (W b n : ℕ) (rulers : Cmd) :=
  dup_easy.choose.join (leftCmd (getRulers W b n rulers))

noncomputable def bank (W b n : ℕ) (rulers split : Cmd) :=
  ((prefixCmd W b n rulers).join enter_easy.choose).join (rightCmd (rightCmd split))

noncomputable def unbank (W b n : ℕ) (rulers merge : Cmd) :=
  ((prefixCmd W b n rulers).join leave_easy.choose).join (rightCmd merge)

/-- Local execution with an arbitrary finite height of already parked data. -/
noncomputable def LocalFits (env : Env) (c : Cmd) (src dst : Tree) (t : ℕ) : Prop :=
  ∀ deck base, DeckCap base deck → Fits env c (pile 0 src deck) (pile 0 dst deck) t

noncomputable def work (tag raw : Tree) (out : Rulers) (W b n : ℕ) :=
  tag.count+raw.count+size out+(template W b n).count+1

end InterchangeROMOuter.Wire

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native accounting for the center bank's emitted wiring -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter.Wire

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom Space InterchangeAddress InterchangeROMExpose InterchangeROMRecursion
  InterchangeROMBankRulers

noncomputable abbrev out (i : Input) (W : ℕ) : Wire.Rulers :=
  (send (cutTriple i i.b),send (cutTriple i (BatchRows.groups i.b W)),send (bankHeader i W))

noncomputable def scale (v : Input × ℕ) := v.2+v.1.b+v.1.n+v.1.req.header.count

end InterchangeROMOuter.Wire

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named entry and return commands for the native grouped center -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1500000

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  CommonRegisters GeneratorSyntax InterchangeROMExpose InterchangeROMRecursion InterchangeAddress Space

noncomputable def entry (W b n : ℕ) :=
  Wire.bank W b n InterchangeROMBankRulers.command (InterchangeROMBank.bank b W)
noncomputable def leave (W b n : ℕ) :=
  Wire.unbank W b n InterchangeROMBankRulers.command (InterchangeROMBank.unbank b W)

attribute [local irreducible] InterchangeROMBank.bank InterchangeROMBank.unbank
  InterchangeROMBankRulers.command Wire.bank Wire.unbank

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPayload
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open InterchangeROMRepair InterchangeSpectralFibre InterchangeROMRepair.Physical
  StageScript IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip.Dims Space
  InterchangeROM

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}

noncomputable abbrev Address (x : Data) (P G S : Tape) (f : ℕ) := Physical.Positions P G S x.a x.m x.b f
noncomputable abbrev Wide (x : Data) (P G S : Tape) (f : ℕ) (D : Type) :=
  Physical.Bank x.Ground (Fin x.labels) (x.Address P G S f × D) x.WideIndex
noncomputable abbrev Short (x : Data) (P G S : Tape) (f : ℕ) (D : Type) :=
  Physical.Bank x.Ground (Fin x.labels) (x.Address P G S f × D) x.CheckIndex

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two generated bank adapters of the selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  CommonRegisters GeneratorSyntax Interchange InterchangeAddress InterchangeAddress.Request
  InterchangeROMExpose InterchangeROMRepair InterchangeROMRecursion InterchangeSpectralFibre

noncomputable def templateEnter (x : Template.Data) := entry (rows x) x.b (slots x)
noncomputable def templateLeave (x : Template.Data) := leave (rows x) x.b (slots x)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The sign-conditioned correction on packed check banks

The first input row is the numerical sign mask, repeated at each payload cell.
It supplies the scaffold for both transposes, including when the check width
vanishes. A single finite lookup at each cell produces both correction blocks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangePayloadBank

variable {D A : Type} [Fintype D] [DecidableEq D] {s p w m : ℕ} {P : A → Type}

/-- The checked cell ROM applied to the whole bank at once, with the physical
input and output orders supplied as literal lists of numbered roles. -/
noncomputable def kernel (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) : Cmd :=
  romPayload 0 oi.length (spelledTable (checkTable p s m t oi ii))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correction on the native header and the two live check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

/-- Run the mask generator on a copy of the physical header. -/
noncomputable def prependMask (emit : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass)
    ((clone 0 1 2).join (emit.join ((pack 0).join ((move 1 0 2).join (pack 0)))))

/-- Duplicate the first data row while preserving its position in the bank. -/
noncomputable def pairScaffoldCore : Cmd :=
  splitRoot 0 (fun _ => .pass) ((move 0 3 2).join
    (splitRoot 0 (fun _ => .pass)
      ((clone 0 1 2).join ((pack 0).join ((move 1 0 2).join ((move 3 0 2).join (pack 0)))))))

noncomputable def pairScaffold : Cmd := pairScaffoldCore.join (pack 0)

/-- Keep the full bank below the amplification of its first payload row. -/
noncomputable def widenHead : Cmd :=
  pairScaffold.join (splitRoot 0 (fun _=>.pass) (amplify.join (pack 0)))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled correction leaf on an ordinary repair packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

variable {D A X : Type} [Fintype D] [DecidableEq D] {s p w m : ℕ} {P : A → Type}

noncomputable def leaf (emit : Cmd) (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) : Cmd :=
  if ii.isEmpty then .pass
  else (prependMask emit).join (underHeader (widenHead.join (kernel p s m t oi ii)))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single comparison scanner for all active request shapes and radices

The primitive consumes the unary radix and the ordinary field request header. It
builds four unary rulers and expands the ordered comparison at every native
record. Its P192 program and register cutoff do not depend on the geometry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Mask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeSpace NearSquareRoot.Space
  NearSquareRoot.InterchangeROMLeafMasksShape

noncomputable def output {b : ℕ} (x : Request b) :=
  stripe x.rows fun z => mark (InterchangeSpectralStep.direction (number z.2.1) (number z.2.2.2.1))

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape (counts)

theorem rulerScan {I : Type} (b : I → ℕ) (x : (i : I) → Request (b i))
    (hb : ∀ i, 2 ≤ b i)
    (valid : ∀ i, solid (x i).before ∧ solid (x i).between ∧ solid (x i).after_) :
    BoundedTask (fun i => (x i).rows.count) (fun i => (x i).rows.count)
      (fun i => send (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers (x i))) (fun i => output (x i)) := by
  let p i := layout (x i).before
  let h i := line (b i) (x i).width
  let g i := layout (x i).between
  let z i := layout (x i).after_
  let N i := (x i).rows.count
  let w (i : I) : ℝ := N i
  have nCount i : N i = (p i).count * ((h i).count * ((g i).count * ((h i).count * (z i).count))) := by
    change (((p i).cart ((h i).cart ((g i).cart ((h i).cart (z i)))))).count = _
    simp only [Series.count_cart]
  have pp i : 0 < (p i).count := by simpa only [p,Dims.space] using wide _ (valid i).1
  have hp i : 0 < (h i).count := by
    dsimp only [h]; rw [lineSize]; exact Nat.pow_pos (by have := hb i; omega)
  have gp i : 0 < (g i).count := by simpa only [g,Dims.space] using wide _ (valid i).2.1
  have zp i : 0 < (z i).count := by simpa only [z,Dims.space] using wide _ (valid i).2.2
  have one i : 1 ≤ w i := by
    dsimp only [w]; rw [nCount]; exact_mod_cast Nat.mul_pos (pp i) (Nat.mul_pos (hp i) (Nat.mul_pos (gp i) (Nat.mul_pos (hp i) (zp i))))
  have fit i := counts (p i).count (h i).count (g i).count (z i).count (pp i) (hp i) (gp i) (zp i)
  have sizeBound : Volume w (fun i => send (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers (x i))) := by
    refine ⟨20,fun i => ?_⟩
    change (size (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers (x i)) : ℝ) ≤ (20:ℕ) * (N i : ℝ)
    have e := fit i
    have e' := nCount i
    have positive := (Nat.mul_pos (pp i) (Nat.mul_pos (hp i) (Nat.mul_pos (gp i) (Nat.mul_pos (hp i) (zp i)))))
    have num : size (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers (x i)) ≤ 20 * N i := by
      change size (tally (p i).count,tally (h i).count,tally (g i).count,tally (z i).count,
        tally ((g i).count*((h i).count*(z i).count))) ≤ 20*N i
      simp only [size_prod,size_tally,tally_length]
      omega
    exact_mod_cast num
  let read := fun (f : (Tally × Tally × Tally × Tally × Tally) → Tally) (run : Easy f) =>
    Carries.func one sizeBound f run
  have pR := read Prod.fst (by fun_prop)
  have hR := read (fun a => a.2.1) (by fun_prop)
  have gR := read (fun a => a.2.2.1) (by fun_prop)
  have zR := read (fun a => a.2.2.2.1) (by fun_prop)
  have reduced (i : I) : (((h i).count * ((h i).count * (z i).count) : ℕ) : ℝ) ≤ w i := by
    dsimp only [w]
    rw [nCount]
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (gp i))).trans
      (Nat.le_mul_of_pos_left _ (pp i))
  have nested := SpectralHeaders.nestedMasks h z hp zp (mark .gt) (mark .eq) (mark .lt)
    reduced hR zR
  have hc (i : I) (a y : Block (b i) (x i).width) :
      SpectralRuns.mask (h i) ((h i).index a) (mark .gt) (mark .eq) (mark .lt) y =
        mark (InterchangeSpectralStep.direction (number a) (number y)) := by
    let : NeZero (b i) := ⟨by have := hb i; omega⟩
    rw [← SpectralMask.rankTag_number]
    unfold SpectralRuns.mask SpectralMask.rankTag
    dsimp only [h]
    split_ifs <;> rfl
  simp_rw [hc] at nested
  let tail (i : I) := (h i).cart (z i)
  let f (i : I) (a : Block (b i) (x i).width) (c : Block (b i) (x i).width × Pin (x i).after_) :=
    mark (InterchangeSpectralStep.direction (number a) (number c.1))
  have sizeMark (o : Ordering) : (mark o).count ≤ 3 := by cases o <;> decide
  have ex := SpectralTile.tile p h g tail f pp hp gp (fun i => by
      simp only [tail,Series.count_cart]; exact Nat.mul_pos (hp i) (zp i))
    3 (fun i a c => sizeMark _) (fun i => by simp only [tail,Series.count_cart,w,nCount]; rfl)
    pR hR gR nested
  apply (carries_bounded ex).conform (fun i => Nat.ceil_natCast _) (fun i => Nat.ceil_natCast _) (fun i => rfl)
  intro i
  rfl

noncomputable abbrev Shape := { s : Sigma Request // 2 ≤ s.1 ∧ solid s.2.before ∧ solid s.2.between ∧ solid s.2.after_ }

/-- The physical code is chosen once from a domain containing all legal
descriptor and radix values; the width and the tapes are runtime inputs. -/
theorem universal :
    BoundedTask (fun s : Shape => cost s.val.2) (fun s : Shape => cost s.val.2)
      (fun s => .fork (send (tally s.val.1)) s.val.2.header) (fun s => output s.val.2) := by
  let b (s : Shape) := s.val.1
  let x (s : Shape) := s.val.2
  have p := prepare_solid b x (fun s => s.property.1) (fun s => s.property.2)
  have q := rulerScan b x (fun s => s.property.1) (fun s => s.property.2)
  have large (s : Shape) : (x s).rows.count ≤ cost (x s) := Nat.le_add_right _ _
  apply (p.compose q).bound 2 1
  · intro s
    change cost (x s) + (x s).rows.count + 1 ≤ 2 * (cost (x s) + 1)
    have := large s
    simp only [two_mul]
    omega
  · intro s
    rw [max_eq_left (large s), one_mul]

noncomputable def scanner : Cmd := universal.forget.choose

theorem scanner_fits : ∃ K, ∀ {b : ℕ} (x : Request b) (_ : 2 ≤ b) (_ : solid x.before)
    (_ : solid x.between) (_ : solid x.after_) (env : Env) (r : Deck),
    Fits env scanner (pile 0 (.fork (send (tally b)) x.header) r) (pile 0 (output x) r)
      (K * (cost x + 1)) := by
  obtain ⟨K,hK⟩ := universal.forget.choose_spec
  refine ⟨K, fun {b} x hb hp hg hs env r => ?_⟩
  let s : Shape := ⟨⟨b,x⟩,hb,hp,hg,hs⟩
  exact hK s env r

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shape-compiled mask for one chosen interchange field

The emitted constants are just the radix and the cuts. Inside the native record
stream, comparison of the selected pair depends on the two field coordinates
and is independent of the remaining slots and all three spectator tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Mask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port InterchangeAddress InterchangeROMAddress
  Space CommonRegisters GeneratorSyntax

noncomputable def command (b n j : ℕ) : Cmd :=
  InterchangeROMMaskCompile.compiled scanner (parameter b n j)

theorem within : ∃ R, ∀ b n j, Within R (command b n j) := by
  obtain ⟨R,h⟩ := InterchangeROMMaskCompile.uniform_registers scanner
  exact ⟨R,fun _ _ _ => h _⟩

noncomputable def maskRow {J : Type} {n b : ℕ} (ord : J ≃ Fin n)
    (P G B : Tape) (f : ℕ) (j : J) :=
  stripe (arrays ord (line b f) P G B) fun a =>
    mark (InterchangeSpectralStep.direction (number (a.2.1 j)) (number (a.2.2.2.1 j)))

noncomputable def request {J : Type} {n : ℕ} (ord : J ≃ Fin n)
    (P G B : Tape) (b f : ℕ) (j : J) : Request b where
  before := preamble ord P G (field b f) (false,j)
  between := silence ord G (field b f) (false,j) (true,j)
  after_ := appendix ord G B (field b f) (true,j)
  width := f
  recordWidth := 1
  contents _ := .atom false

theorem solid_request {J : Type} {n b : ℕ} (ord : J ≃ Fin n) (j : J)
    (P G B : Tape) (hp : solid P) (hg : solid G) (hs : solid B) (hb : 2 ≤ b) (f : ℕ) :
    let r := request ord P G B b f j
    solid r.before ∧ solid r.between ∧ solid r.after_ := by
  have rack (s : ℕ) : solid (Rack (field b f) s) := fun k h => (source_radix _ _ _ _ h) ▸ hb
  simp only [request,preamble_false,silence_false_true,appendix_true,solid_cat,leftF,rightF]
  exact ⟨⟨hp,rack _⟩,⟨rack _,hg,rack _⟩,rack _,hs⟩

theorem request_layout {J : Type} [DecidableEq J] {n b : ℕ} [NeZero b]
    (ord : J ≃ Fin n) (P G B : Tape) (f : ℕ) (j : J) :
    let r := request ord P G B b f j
    r.rows.count = (arrays ord (line b f) P G B).count ∧ output r = maskRow (b:=b) ord P G B f j := by
  let early : Lag.early (ranking ord) (false,j) (true,j) := .inl ⟨rfl,rfl⟩
  let ax := twoStops (p:=b) (j:=f) (P:=P) (G:=G) (B:=B) ord (false,j) (true,j) early
  refine ⟨ax.view.cost.symm,?_⟩
  dsimp only [output,request,Request.rows,stock,maskRow]
  rw [ax.view.packet]
  apply congrArg (stripe _)
  funext a
  have e := (two_use ord (false,j) (true,j) early a (a.2.1 j) (a.2.2.2.1 j)).1
  change ax.pair a = (a.2.1 j,a.2.2.2.1 j) at e
  exact congrArg (fun (p : Block b f × Block b f) => mark (InterchangeSpectralStep.direction (number p.1) (number p.2))) e

/-- The same parameter-free scanner acts on each member of a list of pivot
descriptors. Its output already has the original physical record order. -/
theorem scanner_native :
    ∃ K : ℕ, ∀ {J : Type} [DecidableEq J] {n b : ℕ} (ord : J ≃ Fin n) (j : J)
      (P G B : Tape) (_ : 2 ≤ b) (_ : solid P) (_ : solid G) (_ : solid B)
      (f : ℕ) (env : Env) (deck : Deck),
      let q := parameter b n (ord j).val
      let h := header f P G B
      let d := InterchangeROMMaskCompile.desc (q,h)
      Fits env scanner (pile 0 (send d) deck) (pile 0 (maskRow (b:=b) ord P G B f j) deck)
        (K*((arrays ord (line b f) P G B).count + (size d+1)^2+1)) := by
  obtain ⟨K,run⟩ := scanner_fits
  refine ⟨K,?_⟩
  intro J inst n b ord j P G B hb hp hg hs f env deck
  dsimp only
  let : NeZero b := ⟨by omega⟩
  let r := request ord P G B b f j
  have hrs := solid_request ord j P G B hp hg hs hb f
  have out := request_layout (b:=b) ord P G B f j
  have desc : InterchangeROMMaskCompile.desc (parameter b n (ord j).val,header f P G B) =
      InterchangeROMLeafMasksShape.descriptor r :=
    InterchangeROMMaskCompile.desc_numeric ord P G B b f j j
  rw [desc,← out.1,← out.2]
  exact run r hb hrs.1 hrs.2.1 hrs.2.2 env deck

/-- A single uniform polynomial for literal and shape setup, plus one linear
scan of the output cells. Width zero yields one field value. -/
theorem command_bounded :
    ∃ C D : ℕ, ∀ {J : Type} [DecidableEq J] {n b : ℕ} (ord : J ≃ Fin n) (j : J)
      (P G B : Tape) (_ : 2 ≤ b) (_ : solid P) (_ : solid G) (_ : solid B)
      (f : ℕ) (env : Env) (deck : Deck) (base : ℕ), DeckCap base deck →
      let q := parameter b n (ord j).val
      let h := header f P G B
      let w := C * ((arrays ord (line b f) P G B).count + (size (q,h)+1)^D + 1)
      BoundedFits env (command b n (ord j).val) (pile 0 (send h) deck)
        (pile 0 (maskRow (b:=b) ord P G B f j) deck) w (base+w) w := by
  obtain ⟨K,run⟩ := scanner_native
  obtain ⟨C,D,proj⟩ := InterchangeROMMaskCompile.compiled_bounded scanner K 2
  exact ⟨C,D, fun ord j P G B hb hp hg hs f env deck base hd =>
    proj _ _ _ _ env deck base hd (run ord j P G B hb hp hg hs f env deck)⟩

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMaskRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the persistent mask row from individual direction rows

The physical input and output are banks of whole address streams. Each input
stream contains a single three-way comparison at every address. One four-register
program combines them into the singleton stream containing the little-endian sign
mask at every address. Its coefficient is computable from the layout and its
linear clock is independent of the number of addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax LoomRegisters Space

noncomputable def maskRowsCommand (rank : ℕ) (pos : List ℕ) :=
  alignedCommand rank (Series.natural 1) (RegisterTable.command (maskResultTable pos))

/-- Return the bare mask stream for parking alongside the data bank. -/
noncomputable def maskRowCommand (rank : ℕ) (pos : List ℕ) := (maskRowsCommand rank pos).join (cellCommand 0)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the persistent repair mask directly from the parent header

The rank list selects native slots. The bit-position list selects where the
corresponding three-way comparisons contribute to the repair lookup index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROMRepair InterchangeROMRepair.Physical

noncomputable def emit (b n : ℕ) (ranks : List ℕ) (scaffold : ℕ) (pos : List ℕ) : Cmd :=
  (collect Mask.scanner b n ranks).join (maskRowCommand scaffold pos)

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native sign-dependent Hermite leaf from a raw selected repair table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROM InterchangeROMMaskCompile

noncomputable def nativeLeaf (b n : ℕ) (ranks : List ℕ) (scaffold : ℕ) (pos : List ℕ)
    (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) : Cmd :=
  leaf (emit b n ranks scaffold pos) p s m t oi ii

noncomputable def sign {J : Type} {m b f : ℕ} {P G B : Tape} (chooseSlot : Fin m → J)
    (a : Keys P G B J (Block b f)) (j : Fin m) : Bool :=
  decide (number (a.2.2.2.1 (chooseSlot j)) < number (a.2.1 (chooseSlot j)))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable row-linear price for selected-field mask commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Mask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port InterchangeAddress InterchangeROMAddress Space

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Mask (request)
open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Mask (request_layout)

/-- A bound on the two literal cuts and the runtime header in terms of the
number of address digits, retaining the symbolic template dimensions. -/
theorem shape_power (D : ℕ) : ∃ A : ℕ, ∀ {J : Type} [DecidableEq J] {n b : ℕ}
    (ord : J ≃ Fin n) (j : J) (P G B : Tape) (_ : 2 ≤ b)
    (_ : ∀ k ∈ P ++ G ++ B, 2 ≤ k ∧ k ≤ b) (f : ℕ),
    (size (parameter b n (ord j).val,header f P G B)+1)^D ≤
      ((4*b+8*n+24)^D*A) * (arrays ord (line b f) P G B).count := by
  obtain ⟨A,hA⟩ := poly_exp D
  refine ⟨A,?_⟩
  intro J inst n b ord j P G B hb ok f
  let : NeZero b := ⟨by omega⟩
  let r := request ord P G B b f j
  let a : Request b := ⟨P,G,B,f,1,fun _ => .atom false⟩
  have ar : Request.Admissible r := by
    apply Request.admissible_inherited hb ok
    intro k hk
    simp only [r,request,preamble_false,silence_false_true,appendix_true, List.mem_append] at hk
    rcases hk with (((hp | hr) | (hr | hg | hr)) | (hr | hs))
    · exact .inr (by simp [hp])
    · exact .inl (source_radix _ _ _ _ hr)
    · exact .inl (source_radix _ _ _ _ hr)
    · exact .inr (by simp [hg])
    · exact .inl (source_radix _ _ _ _ hr)
    · exact .inl (source_radix _ _ _ _ hr)
    · exact .inr (by simp [hs])
  have hd : a.digits ≤ r.digits := by
    simp only [a,r,request,Request.digits,preamble_false,silence_false_true,appendix_true,
      List.length_append]
    omega
  have hs := (Request.header_count_le a ok).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hd 1))
  change size (header f P G B) ≤ (2*b+8)*(r.digits+1) at hs
  have hq : size (parameter b n (ord j).val) ≤ 2*b+8*n+14 := by
    simp only [parameter,InterchangeROMMaskCompile.numeric,size_prod,size_tally,tally_length]
    have hj := (ord j).isLt
    omega
  have hd0 : 0 < r.digits+1 := by omega
  have hq' := hq.trans (Nat.le_mul_of_pos_right _ hd0)
  have hc : size (parameter b n (ord j).val,header f P G B)+1 ≤
      (4*b+8*n+24)*(r.digits+1) := by
    simp only [size_prod,Nat.add_mul,Nat.mul_assoc] at *
    omega
  have hp := Request.pow_digits_le r hb ar
  have hn := (request_layout (b:=b) ord P G B f j).1
  calc
    _ ≤ ((4*b+8*n+24)*(r.digits+1))^D := Nat.pow_le_pow_left hc _
    _ = (4*b+8*n+24)^D*(r.digits+1)^D := Nat.mul_pow ..
    _ ≤ (4*b+8*n+24)^D*(A*2^r.digits) := Nat.mul_le_mul_left _ (hA r.digits)
    _ = ((4*b+8*n+24)^D*A)*2^r.digits := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (hp.trans hn.le)

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepConcrete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fully assembled numeric spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

/-- All opcodes depending on a template use only its numeric data. -/
noncomputable def nativeCommand (b n j p half : ℕ) (inv : Bool) : Cmd :=
  command (Physical.Mask.command b n j) b n j p half inv

noncomputable def nativeRegs := regs Physical.Mask.within.choose

noncomputable def maskTime (b n j : ℕ) (h : Header) (rows : ℕ) :=
  Physical.Mask.command_bounded.choose *
    (rows + (size (Physical.Mask.parameter b n j,h)+1)^Physical.Mask.command_bounded.choose_spec.choose + 1)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankConcrete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled packed bank sweeps from the recursive interchange callback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress
  GeneratorSyntax InterchangeSpectralFibre
open Physical (Positions directions Allowance Bank sweep)

noncomputable def command (a m l s b p half : ℕ) (inv : Bool) : Cmd :=
  compile a m l s inv (fun j => Sweep.nativeCommand b (a+m+a) j p half inv)

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {D : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "J" => Fin (a+m+a)
local notation "ord" => Equiv.refl J

noncomputable abbrev request (w : ℕ) (pay : Series D) (j : J) (g : X → D → R) : Request b :=
  Sweep.request ord (fun _ : Unit => P) (fun _ => G) (fun _ => S) (fun _ => f) (fun _ => w)
    (fun _ => pay) j p (fun _ => g) ()

end InterchangeROMRepair.SweepBank

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The repair command generated from a numeric interchange template

Every instruction is built from the stored characteristic, chart, check
matrix and shape. The same register count works for every finite template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax CommonRegisters
  Interchange.Template

noncomputable def matrixLeaf (x : Data) (k : LocalTable.Kind) : Cmd :=
  LocalTable.Lift.command k x.modulusIndex x.labels (rows x) (checks x) x.m (half x) x.repair

noncomputable def sweepLeaf (x : Data) (inverse : Bool) : Cmd :=
  SweepBank.command x.a x.m x.labels (checks x) x.b x.modulusIndex (half x) inverse

noncomputable def correct (x : Data) : Cmd :=
  let js := indices x.labels (checks x)
  Correction.nativeLeaf x.b (slots x) (ranks x) 0 (List.range x.m) x.modulusIndex (checks x)
    x.m x.repair js js

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive-call ledger of the compiled auxiliary sweeps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch LoomRegisters
open Physical (Positions Allowance Bank)

variable {J A : Type} {D : A → Type}

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)

noncomputable def emitted (w : ℕ) (pay : Series E) (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s)) :
    List (Request b) :=
  (calls (banks l s) (fun j _ => update inv (half:R) j) (order a m inv) (streams x y)).map
    fun q => request w pay q.1 q.2.2

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local work and the coefficient of recursive costs in the spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax LoomRegisters InterchangeBatch
open InterchangeROMRepair.Physical (Allowance)

/-- The physical local overhead is linear in the number of occupied record cells, plus the
header setup. Its radix-dependent coefficient is independent of the field width. -/
noncomputable def localCharge (b n j p half : ℕ) (inv : Bool) (h : Header) (hdr : Tree)
    (rows width : ℕ) :=
  let cells := rows*(width+1)+1
  let Q := (2*p+11)*cells
  let T := headerTime (numericSpec b n [(j,j)]) h pivotK pivotDegree
  let M := maskTime b n j h rows
  M + Physical.Broadcast.factor*Q + SweepTable.factor p half inv*cells +
    T + 110*(hdr.count+3) + 2*Q + (send h).count + 10 +
    2000*((send h).count+5*Q+1)

end InterchangeROMRepair.Sweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPrice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective scan factors for an entire packed spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax LoomRegisters InterchangeBatch
open InterchangeROMRepair.Physical (Allowance)

noncomputable def shapeCharge (b n j : ℕ) (h : Header) (hdr : Tree) (rows : ℕ) : ℕ :=
  maskTime b n j h rows + headerTime (numericSpec b n [(j,j)]) h pivotK pivotDegree +
    110*(hdr.count+3) + 2001*(send h).count + 2010

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPriceHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable row support for the mask, pivot and saved headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeROMAddress InterchangeAddress

noncomputable abbrev maskK := Physical.Mask.command_bounded.choose
noncomputable abbrev maskD := Physical.Mask.command_bounded.choose_spec.choose

noncomputable def overhead (q : Descriptor) : ℕ :=
  maskK*((size q+1)^maskD+1) + headerTime (singletonSpec q) q.2 pivotK pivotDegree +
    110*(size (InterchangeROMMaskCompile.desc q).2+3) + 2001*size q.2 + 2010

theorem polynomial : Dom (@size Descriptor _) overhead := by
  let W := @size Descriptor _
  have top : Dom W W := Dom.base _
  have spec : Dom W (fun q => size (singletonSpec q)) :=
    (top.add (Dom.const W 2)).mono fun q => by
      simp only [W,singletonSpec,size_prod,size_cons,size_nil]; omega
  have h : Dom W (fun q => size q.2) :=
    top.mono fun q => by simp only [W,size_prod]; omega
  have z : Dom W (fun q => size (singletonSpec q,q.2)+1) :=
    ((spec.add h).add (Dom.const W 2)).mono fun q => by simp [size_prod]
  have d : Dom W (fun q => size (InterchangeROMMaskCompile.desc q).2) :=
    InterchangeROMMaskCompile.desc_poly.length.mono fun q => by
      simp only [size_prod]; omega
  have t : Dom W (fun q => headerTime (singletonSpec q) q.2 pivotK pivotDegree) :=
    (((Dom.const W 5).mul spec).add ((Dom.const W pivotK).mul (z.pow pivotDegree))).add (Dom.const W 20)
  exact (((((Dom.const W maskK).mul (((top.add (Dom.const W 1)).pow maskD).add
    (Dom.const W 1))).add t).add ((Dom.const W 110).mul (d.add (Dom.const W 3)))).add
    ((Dom.const W 2001).mul h)).add (Dom.const W 2010)

noncomputable abbrev deg := polynomial.choose
noncomputable abbrev coeff := polynomial.choose_spec.choose
noncomputable abbrev factor := (Physical.Mask.shape_power deg).choose

/-- Coefficient of the row count in all header work for one physical spectral field. -/
noncomputable def headerPrice (b n : ℕ) : ℕ := maskK + Physical.Mask.linearPrice coeff deg factor b n

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepLinear
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Template-computable linear time and peak space for a compiled spectral sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

noncomputable def rate (b n p half : ℕ) (inv : Bool) := headerPrice b n+scanRate p half inv

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable time and space coefficients for both compiled check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch
open Physical (Positions Allowance Bank sweep directions)
open InterchangeSpectralFibre (lift)

noncomputable def price (a m l s b p half : ℕ) (inv : Bool) : ℕ × ℕ :=
  let n := 2*(l*s)
  let v := packetRate n p (Sweep.headerPrice b (a+m+a))
  let k := Sweep.rate b (a+m+a) p half inv
  (clockRate m n k v,spaceRate k v)

end InterchangeROMRepair.SweepBank

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTablePhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of the ground rectangle matrices on packed physical rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMStage InterchangeROMTable LoomRegisters Space

noncomputable def command (c : Parameters) (t : Frame.Table) : Cmd :=
  romPayload 0 (expandRoles t.2.2 c.2.2.1).length (bytes c t)

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedSweepPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive charges and uniform time/space for the two selected sweep leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
set_option maxRecDepth 2600
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress InterchangeROM
  Interchange.Template InterchangeSpectralFibre

noncomputable def sweepPrice (x : Data) (inv : Bool) :=
  SweepBank.price x.a x.m x.labels (checks x) x.b x.modulusIndex (half x) inv

noncomputable def sweepFactor (x : Data) :=
  max (max (sweepPrice x false).1 (sweepPrice x false).2)
    (max (sweepPrice x true).1 (sweepPrice x true).2)

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the exact address word selected by a stage operand

The same raw chart lookup supplies both the emitted code and its recursive
price. The interpretation theorem uses the catalog verified by the selected
template. Its exact word ledger is valid for every address and every
choice of payload predicate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMStage InterchangeAddress
  InterchangeROMRepair.Physical GeneratorSyntax InterchangeSpace

noncomputable abbrev stageRows (x : Data) (P G S : Tape) (f : ℕ) [NeZero x.b] :=
  arrays (Equiv.refl (Fin (x.a+x.m+x.a))) (line x.b f) P G S

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordUniform
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One computable movement coefficient for every scalar row of a chosen stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMTable Space

/-- The clock for a row depends on its record geometry and an absolute
polynomial degree. It is the same for every chart operand and every value. -/
noncomputable def rowMass (e : ℕ) (hdr : InterchangeROMAddress.Header) (N width : ℕ) :=
  (N+1)*(width+1+(size hdr+1)^e)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-coefficient mixing on encoded complex records

Each coefficient row has a fixed common binary denominator. Multiply the decoded signed
magnitudes by fixed integers, add with arbitrary-length signed accumulators, truncate once
by a binary shift, and then re-encode the width requested on the ruler. Cost is linear
in the combined lengths of the records, for the whole fixed coefficient matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication IntegerMultiplication.Code KernelPass

theorem content_sumRecords {i : ℕ} (v : Fin i → Grid.Coef) :
    Grid.content (sumRecords v) = ∑ j, Grid.content (v j) := by
  induction i with
  | zero => simp [sumRecords, content_zeroRecord]
  | succ i ih =>
    rw [Fin.sum_univ_succ]
    change Grid.content ((List.ofFn v).foldr _ _) = _
    rw [List.ofFn_succ, List.foldr_cons, Grid.key_P, ← ih]
    rfl

theorem content_accumulateRow {i w : ℕ} (r : Fin i → Coefficient) (v : Fin i → Dusk.Grain w) :
    Grid.content (accumulateRow r (List.ofFn (fun j => Dusk.mark (v j)))) =
      accum r (Grid.aspect ∘ v) := by
  unfold accumulateRow accum
  rw [content_sumRecords]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Iter.entry, content_scaleRecord, Grid.pullG]
  rfl

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open KernelSelectorAlign (Column decode decode_length flatBits_decode)
open KernelScaleSpectator (expand)

/-- The active ordinal order covers every mathematical address exactly once. -/
noncomputable def addressEquiv (a h : ℕ) : Fin (2^((a+1)*(2*h))) ≃ KernelPass.Addr (a+1) h where
  toFun := fun n => address a h n
  invFun := rank
  left_inv := rank_address
  right_inv := address_rank

end KernelScaleLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPacked
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete packed semantics of a fixed dyadic row mix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code KernelPass KernelPassMix

variable {i o : ℕ}

/-- A headroom certificate identifies the stored record with the correctly
rounded dyadic row sum. -/
theorem packed_eq_rounded {w : ℕ} (r : Fin i → Coefficient) (x : Fin i → Dusk.Grain w)
    (fit : Grid.focus w (Grid.divA (denom r) (accum r (Grid.aspect ∘ x)))) :
    packed r x = rounded r x := by
  unfold packed rounded
  rw [Grid.fit_small, Grid.rest_r, content_accumulateRow]
  rw [Grid.rest_r, content_accumulateRow]
  have h : (2:ℤ)^w ≤ 2^(w+1) := pow_le_pow_right₀ (by decide) (Nat.le_succ _)
  exact ⟨fit.1.trans_le h,fit.2.trans_le h⟩

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseField
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open IntegerMultiplication Code KernelPassMix PhysicalWalsh PhysicalWalsh.ChildLanes

/-- Transform the two middle bits while preserving both spectator indices. -/
noncomputable def applyField {P B w : ℕ} (x : Field P B w) : Field P B w :=
  fun g j b => transform (fun a => x g a b) j

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Range guards at the actual recursive Walsh inputs

For a terminal piece, each quadruple in each pair of spectator positions has
to fit the four accumulators. At a recursive node the mix and scale guards
apply only at instructions actually reached by the template; the child guard
recurses on the particular lane resulting from all preceding instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

variable {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W)

noncomputable def nodeGuards : Guards (a+1) (layout (coords a W) Shape.w) := guards (coords a W) Shape.w (fun _ _ _ => True)
  (fun axis s => Good hW p (descend (a+1) W axis s))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The dispatch tag and both stack boundaries are specified by a concrete
recursive transform of actual input records. -/
noncomputable def spec (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s) : RecSpec (Invocation hw p) Shape where
  world := Invocation.shape
  level := Shape.level
  child := childShape (a+1) W
  decreases := by rintro s v ⟨hs,_,i,rfl⟩; change s.level-1 < s.level; omega
  payload i := buffer (a+1) i.shape i.row
  reply i := buffer (a+1) i.shape (run hw p i.shape i.row)
  scan := scan
  arena := arena
  arena_le := cost

/-- A recursive child request made from one reached valid lane. -/
noncomputable def childInvocation (v : Invocation hw p) (positive : 0 < v.shape.level) (i : Fin (a+1))
    (r : Data v.shape) (good : Good hw p (descend (a+1) W i v.shape) r) : Invocation hw p :=
  ⟨descend (a+1) W i v.shape, r, child_divisible v.shape i positive v.batches, good⟩

/-- The full bit volume of a node. All descendants keep the same outer
record-width key; their exact number of records falls by `W`. -/
noncomputable def chargeLayout (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s) :
    ChargeLayout (spec hw p scan arena cost) W ℕ where
  key := Shape.w
  volume s := (count (a+1) s : ℝ) * (s.w+1)
  nonnegative _ := by positivity
  childKey := by rintro s v ⟨_,_,i,rfl⟩; rfl
  childLevel := by rintro s v ⟨h,_,i,rfl⟩; change s.level-1+1 = s.level; omega
  childVolume := by
    rintro s v ⟨h,hd,i,rfl⟩
    have eq := volume_split s i h hd
    have eq' : (W:ℝ)*count (a+1) (descend (a+1) W i s) = count (a+1) s := by exact_mod_cast eq
    change (count (a+1) (descend (a+1) W i s) : ℝ)*(s.w+1) ≤ _
    apply (le_div_iff₀ (show (0:ℝ)<W by exact_mod_cast hw)).mpr
    rw [← eq']; ring_nf; rfl

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- One record stream beginning at ordinal zero, including every padded row. -/
noncomputable def words {w : ℕ} (N : ℕ) (x : ℕ → Dusk.Grain w) := (List.range N).map (Dusk.mark ∘ x)

namespace Root

noncomputable abbrev size (b : Root) := extent (a+1) W b.k b.s

noncomputable abbrev stream (b : Root) (n : ℕ) := words (b.size (a:=a) (W:=W)) (b.stage hw p n)

end Root

/-- A fixed command on admissible individual root calls provides the raw
packet interface to the recursive piece evaluator. -/
noncomputable abbrev Admissible := {v : Invocation hw p // count (a+1) v.shape ≤ 2^(v.shape.w+1)}

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBoundary
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open IntegerMultiplication Code Space

variable {I : Type}

theorem words_ofFn {w : ℕ} (n : ℕ) (x : ℕ → Dusk.Grain w) :
    words n x = (List.ofFn (fun j : Fin n => x j)).map Dusk.mark := by
  rw [words,← List.map_map,map_range]

noncomputable abbrev H := (Tally × Tally) × Tally
noncomputable abbrev R := List Dusk.Pair
noncomputable def beginPass (p : H × R) := (p.1,(p.1.1,p.2))
noncomputable def enter (p : H × (Tally × R)) := ((p.1.1,p.2.1),(p.1,p.2.2))
noncomputable def leavePass (p : ((Tally × Tally) × Tally) × R) := (p.1.1,(p.1.2,p.2))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChildAdapter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parking the parent descriptor across a recursive Walsh call

The caller's enriched grid packet contains a singleton work row. The down
command emits the tagged child descriptor and that same row, with the parent's
entire header beneath them. The up command restores the singleton row bank
and its original header after the child returns.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ChildAdapter

open IntegerMultiplication Code Space PhysicalWalsh

/-- The five unary bank parameters precede the compact parent descriptor. -/
noncomputable def saved (a W : ℕ) (s : Shape) : Parent :=
  (PhysicalWalshGrid.header (coords a W) Shape.w s, Header.wire (a+1) s)

end PhysicalWalshNode.ChildAdapter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Terminal command of the selected-bit Walsh interpreter

Starting with the compact recursion descriptor and the single ordered stream,
the command mints its strided two-bit rulers, evaluates all four-point fibers,
and returns the same compact descriptor with the transformed stream. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code
open PhysicalWalshBase (storedAt ordinalStoredBounded fieldHeader fieldVolume)

/-- The stored result agrees with the guarded recursive semantics on every
occupied ordinal of the terminal piece. -/
theorem base_flat_stored (A : ℕ) (s : Shape) (x : Data s) (zero : s.level=0) (room : baseGuard s x) :
    flat A s (storedAt s.suff x) = flat A s (base s x) := by
  apply List.map_congr_left
  intro n mem
  have hn := List.mem_range.mp mem
  rw [base_count A s zero] at hn
  have hp : n/s.suff/4 < s.pref := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2
    ((Nat.div_lt_iff_lt_mul s.suff_pos).2 hn)
  have h := room ⟨_,hp⟩ ⟨_,Nat.mod_lt n s.suff_pos⟩ ⟨n/s.suff%4,Nat.mod_lt _ (by decide)⟩
  exact congrArg Dusk.mark (PhysicalWalshGrid.packed_eq_rounded _ _ (KernelPassMix.divA_fits _ _ _ h))

/-- One fixed bounded command for any family of terminal calls, retaining the
compact descriptor expected by the recursive caller. -/
theorem baseBounded {I : Type} (A : ℕ) (s : I → Shape) (x : (i : I) → Data (s i))
    (zero : ∀ i, (s i).level=0) (room : ∀ i, baseGuard (s i) (x i)) : ∃ d : ℕ,
    let b i := (count A (s i)+1)*((s i).w+1) + (Header.scale A (s i)+1)^d
    Space.BoundedTask b b (fun i => send (Header.wire A (s i),flat A (s i) (x i)))
      (fun i => send (Header.wire A (s i),flat A (s i) (base (s i) (x i)))) := by
  obtain ⟨d,C,mint⟩ := Header.base_bounded A
  let row i := flat A (s i) (x i)
  let out i := flat A (s i) (base (s i) (x i))
  let hd i := Header.wire A (s i)
  have init := (show Easy keep by unfold keep; fun_prop).on (fun i => (hd i,row i))
  have rulers := ((mint.on s).forget.left (send ∘ row)).left (send ∘ hd)
  have ops := (ordinalStoredBounded (Shape.pref ∘ s) (Shape.suff ∘ s) (Shape.w ∘ s) x).forget
  have step : Task (fieldVolume (Shape.pref ∘ s) (Shape.suff ∘ s) (Shape.w ∘ s))
      (fun i => send (Header.baseHeader (s i),row i))
      (fun i => send (Header.baseHeader (s i),out i)) := by
    have eq (i : I) := base_flat_stored A (s i) (x i) (zero i) (room i)
    unfold flat at eq
    simpa only [fieldHeader,Header.baseHeader,row,out,flat,Function.comp_apply,
      ← base_count A _ (zero _),eq] using ops
  have last := (show Easy returnWire by unfold returnWire; fun_prop).on
    (fun i => ((Header.baseHeader (s i),out i),hd i))
  have chain := ((init.compose rulers).compose (step.left (send ∘ hd))).compose last
  refine ⟨d+1,?_⟩
  apply (Space.BoundedTask.of_time chain).bound (C+60) (C+60) <;> intro i
  all_goals
    have hp := (s i).pref_pos
    have hs := (s i).suff_pos
    have pr := Nat.mul_le_mul_left (s i).pref hs
    have su := Nat.mul_le_mul_right (s i).suff hp
    have pd := Nat.one_le_pow d (Header.scale A (s i)+1) (by omega)
    have pows := Nat.mul_le_mul_right (Header.scale A (s i)+1) pd
    have mon := Nat.mul_le_mul_left ((Header.scale A (s i)+1)^d) (Nat.le_add_left 1 (Header.scale A (s i)))
    have cm := Nat.mul_le_mul_left C mon
    simp only [Nat.mul_one, Nat.one_mul] at pr su pows mon
    have pw := Nat.mul_le_mul_right (s i).w pr
    have sw := Nat.mul_le_mul_right (s i).w su
    have sz : size (Header.wire A (s i)) = Header.scale A (s i) := rfl
    have totalSize : (send (Header.wire A (s i), flat A (s i) (x i))).count =
        size (Header.wire A (s i), flat A (s i) (x i)) := rfl
    simp only [row,out,hd,fieldVolume,Function.comp_apply,totalSize,size_prod,Header.baseHeader,
      size_tally,tally_length,flat_size,base_count A _ (zero i),pow_succ,sz]
    ring_nf at pr su pw sw pows mon cm ⊢
    omega

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One terminal command for all selected-bit templates

At level zero every arity has exactly two active bits. The descriptor, record
order and four-point transformation therefore agree with those for arity one.
The command below is selected once from a single family of all guarded terminal
inputs. Its compiler file and data-register bound are uniform across templates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space Filter PhysicalWalshNode KernelPass
open GeneratorSyntax CommonRegisters

/-- A terminal command and its common time and space bounds over all arities. -/
structure TerminalProgram where
  command : Cmd
  degree : ℕ
  factor : ℕ
  run : ∀ A s (x : Data s), s.level = 0 → baseGuard s x → ∀ env parked b,
    DeckCap b parked →
    BoundedFits env command (pile 0 (buffer A s x) parked) (pile 0 (buffer A s (base s x)) parked)
      (factor*(allowance A degree s+1)) (b+factor*(allowance A degree s+1))
      (factor*(allowance A degree s+1))

structure Input where
  s : Shape
  row : Data s
  zero : s.level = 0
  room : baseGuard s row

theorem terminal_exists : Nonempty TerminalProgram := by
  obtain ⟨d,c,C,program⟩ := baseBounded 1 Input.s Input.row Input.zero Input.room
  refine ⟨⟨c,d,C,?_⟩⟩
  intro A s x hz room env parked b hb
  have sameCount : count 1 s = count A s := (base_count 1 s hz).trans (base_count A s hz).symm
  have sameWire : Header.wire 1 s = Header.wire A s := by simp [Header.wire,grow,hz]
  have sameFlat (y : Data s) : flat 1 s y = flat A s y := by simp only [flat,sameCount]
  have sameScale : Header.scale 1 s = Header.scale A s := congrArg size sameWire
  have h := program ⟨s,x,hz,room⟩ env parked b hb
  dsimp only at h
  rw [sameCount,sameWire,sameFlat,sameFlat,sameScale] at h
  have cost : (count A s+1)*(s.w+1) + (Header.scale A s+1)^d ≤ allowance A d s := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    omega
  have mono := Nat.mul_le_mul_left C (Nat.succ_le_succ cost)
  exact h.mono mono (Nat.add_le_add_left mono _) mono

/-- The fixed four-point terminal used by every compiled recursive program. -/
noncomputable def terminal : TerminalProgram := Classical.choice terminal_exists

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildAdapterSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contract of the two concrete recursive row frames -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code PhysicalWalshNode

noncomputable def Adapter (d : ℕ) (down : Control → Cmd) (up : Cmd) : Prop :=
  ∀ (a W : ℕ) (axis : Fin (a+1)), ∃ C : ℕ, ∀ (s : Shape), 0 < s.level → ∀ row : Stream,
    let t := (⟨a,W,axis,s⟩ : World)
    let parent := ChildAdapter.saved a W s
    let h := C*((Header.scale (a+1) s+1)^d + ChildAdapter.volume (a+1) s + size row +1)
    let q := send (parent,[row])
    let dst := Tree.fork (.fork (.atom (tag t).1) (send ((tag t).2,row))) (send parent)
    let reply := Tree.fork (send ((tag t).2,row)) (send parent)
    (∀ env park, Fits env (down (a+1,W,axis.val)) (pile 0 q park) (pile 0 dst park) h) ∧
    (∀ env park, Fits env up (pile 0 reply park) (pile 0 q park) h) ∧
    q.count ≤ h ∧ reply.count ≤ h ∧ size parent ≤ h

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling the normalized recursive command on a physical work lane

At each child entry the parent layout enumerates precisely the child's flat
record interval. The parent header is reconstructed on return. The polynomial
degree and the code handling the finite set of slots are fixed independently
of the input width and the contents of the stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass Space PhysicalWalsh

/-- Enriched row-bank layout with the compact descriptor beside the five
physical grid rulers. -/
noncomputable abbrev work (a W : ℕ) := PhysicalWalshContext.routeLayout (coords a W) Shape.w (Header.wire (a+1))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One emitted recursive child call with its parent frame restored -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax

/-- The reached child-leaf obligation at a physical recursive node. -/
noncomputable def LeafRuns {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)
    (op : Op) (cmd : Cmd) : Prop :=
    let vm := spec hw p scan arena cost
    let L := coords a W
    let desc := Header.wire (a+1)
    let f := PhysicalWalshContext.routeOps L PhysicalWalshNode.Shape.w desc (xor a)
      (fun axis s => run hw p (descend (a+1) W axis s))
    let G : Guards (a+1) (work a W) := PhysicalWalshContext.routeGuards L PhysicalWalshNode.Shape.w desc (fun _ _ _ => True)
      (fun axis s => Good hw p (descend (a+1) W axis s))
    PhysicalWalshCompile.Implements f G vm.meter (fun t : vm.Step => t.val.shape)
      (Packed.leaf (a+1) op) cmd

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective dispatch of physical Walsh instructions

The bounded tape program follows the total prefix decoder, including its
zero-row convention for malformed axes and the identity on a diagonal XOR.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext PhysicalWalshCompileChild
open CommonRegisters GeneratorSyntax Filter

/-- All control decisions use natural operands of the finite instruction. -/
noncomputable def dispatch (mix : Op → Cmd) (scale : EffectiveScale.Params → Cmd)
    (xorCode child : Raw → Op → Cmd) (raw : Raw) (op : Op) : Cmd :=
  if op.1 = 0 then mix op
  else if op.1 = 1 then
    if arg op 0 < raw.1 ∧ arg op 1 < raw.1 then
      if arg op 0 = arg op 1 then .pass else xorCode raw op
    else mix zeroOpcode
  else if op.1 = 2 then scale (raw.1-1,op)
  else if op.1 = 3 then
    if arg op 0 < raw.1 then child raw op else mix zeroOpcode
  else .pass

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the physical frame descriptor for all template arities

The generated key contains a cut ruler per group, the grid header, and the
wire to be returned when the work bank has finished. A single descriptor
program reads the arity and the batch width as literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.FrameHeader

open IntegerMultiplication Code Space Staff Carry Strip PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileChild CommonRegisters GeneratorSyntax Filter
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.ChildLanes (size_copies)

noncomputable def fields (a W : ℕ) (s : Shape) : Fields :=
  (rulers a W s,PhysicalWalshGrid.header (coords a W) Shape.w s,Header.wire (a+1) s)

end PhysicalWalshCompile.FrameHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameValues
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Values and storage expenses of the compiled recursive Walsh frames -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.FrameValues

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode ChildLanes

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (cell)

/-- Serialized row values, omitting the grid and compact recursion headers. -/
noncomputable def bank (a W : ℕ) (s : Shape) (y : Fin W → Data s) : List (List Dusk.Pair) :=
  (packet (PhysicalWalshGrid.layout (coords a W) Shape.w) s y).2

end PhysicalWalshCompile.FrameValues

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrames
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective commands for opening and closing each rectangular node bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open GeneratorSyntax CommonRegisters Filter

/-- The pair of exact physical traces used around a recursive tensor program. -/
noncomputable def Framing (a W d : ℕ) (prep restore : Cmd) : Prop := ∀ (hW : 0 < W) (I : Type) (s : I → Shape),
    (∀ i, 0 < (s i).level) → (∀ i, W^(s i).level ∣ (s i).pref) →
    let V := allowance (a+1) d ∘ s
    let layout := routeLayout (coords a W) Shape.w (Header.wire (a+1))
    (∀ x : (i : I) → Data (s i), ClosedRuns prep V V (fun i => buffer (a+1) (s i) (x i))
      (fun i => send (packet layout (s i) (lane (a+1) W (s i) (x i))))) ∧
    (∀ y : (i : I) → Fin W → Data (s i), ClosedRuns restore V V (fun i => send (packet layout (s i) (y i)))
      (fun i => buffer (a+1) (s i) (unlane (a+1) hW (s i) (y i))))

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interchanging two wide slots of a recursive Walsh node

A rectangular command sees only the three unary field widths. The suffix,
including the reserved low bits of the last moving field, travels with every
record. Both runtime and peak space charge this payload at its actual size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Loom Adic NearSquareRoot.InterchangePayload
open NearSquareRoot.Space

namespace Geometry

noncomputable def grid (z : Geometry) := stock 2 (field 2 z.pre) (field 2 z.gap) [] z.wing

end Geometry

namespace Packet

noncomputable def input (t : Packet) := send (t.geometry.header, (List.range t.geometry.grid.count).map t.bits)

noncomputable def output (t : Packet) := send ((List.range t.geometry.grid.count).map (t.bits ∘ SwapOrdinal.source (2^t.geometry.wing) (room (field 2 t.geometry.gap)) 1))

noncomputable def volume (t : Packet) := t.geometry.grid.count * t.width

end Packet

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted residue schedule for an aligned slot XOR

A native window contains the source, destination, and auxiliary chunks in
most-significant-first order. Each of the source bits controls its aligned bit
of the destination. Every opcode reindexes complete rows of spectator data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorSweep

open IntegerMultiplication Code Staff Strip Space Controlled Controlled.PositionProgram Controlled.PositionPreparation

theorem program_length (n G : ℕ) : (program n G).length ≤ 4+3*G := expand_length ..

theorem program_valid {k G : ℕ} (q : Op) (h : q ∈ program (k/3) G) : WellFormed k G q :=
  expand_valid _ _ h

/-- Pulling back a row by the complete schedule applies the single directed
XOR, an involution. The result is valid at every address in the window. -/
theorem program_rows {k G : ℕ} {Y : Type*} (hg : 0 < G) (f : (Fin k → Bool) → Y) :
    (program (k/3) G).foldl (fun b q => b ∘ fun w => act G w q) f = f ∘ directed (gate (k/3)) := by
  have hsd : (gate (k/3)).1 ≠ (gate (k/3)).2.1 := by change (2:Fin 3) ≠ 1; decide
  have twice (w : Fin k → Bool) : directed (gate (k/3)) (directed (gate (k/3)) w) = w := by
    funext j
    obtain ⟨v,rfl⟩ := (threeChunksWithTail k).symm.surjective j
    cases v with
    | inr j => simp [directed]
    | inl v =>
      rcases v with ⟨c,j⟩
      fin_cases c <;> simp [gate,directed,decodePort_encoded,chunkWord,xorFrom]
  funext w
  have h := rows_forward G (program (k/3) G) f (directed (gate (k/3)) w)
  simpa only [program,expand_action G hg (gate (k/3)) hsd,twice,Function.comp_apply] using h

end PhysicalWalsh.XorSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshKernelAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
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

theorem single_len {a h : ℕ} (x : KernelPass.Addr (a+1) h) :
    (singleColumns (List.ofFn x)).length = 2*h := by
  simp [singleColumns, List.length_flatMap, Function.comp_def, Nat.mul_comm]

theorem single_get {a h : ℕ} (x : KernelPass.Addr (a+1) h) (t : Fin h) (b : Fin 2) :
    (singleColumns (List.ofFn x))[2*t.val+b.val]? = some (split a (x t) b) := by
  induction h with
  | zero => exact Fin.elim0 t
  | succ h ih =>
    rw [List.ofFn_succ]
    change (split a (x 0) 0 :: split a (x 0) 1 :: singleColumns (List.ofFn (Fin.tail x)))[_]? = _
    refine Fin.cases ?_ (fun r => ?_) t
    · fin_cases b <;> rfl
    · change (_ :: _ :: _)[2*(r.val+1)+b.val]? = _
      rw [show 2*(r.val+1)+b.val = (2*r.val+b.val)+2 by omega]
      simpa only [List.getElem?_cons_succ, Fin.tail] using ih (Fin.tail x) r

/-- Reading a bit of the natural-number rank recovers its corresponding
binary kernel coordinate, including the little-endian reversal. -/
theorem testBit_rank {a h : ℕ} (x : KernelPass.Addr (a+1) h) (j : Fin (a+1))
    (t : Fin h) (b : Fin 2) :
    (rank x).val.testBit (slots a h (j,t,b)).val = decide (x t j b = 1) := by
  let cs := singleColumns (List.ofFn x)
  let word := flatBits a cs
  let m := j.val*(2*h)+(2*t.val+b.val)
  have hc : cs.length = 2*h := single_len x
  have hl : word.length = (a+1)*(2*h) := by simp [word, hc]
  have hm : m < (a+1)*(2*h) := by
    have := Nat.mul_le_mul_right (2*h) j.isLt
    rw [Nat.succ_mul] at this
    have := pairBound t b
    dsimp [m]
    omega
  have hs : (slots a h (j,t,b)).val = (a+1)*(2*h)-1-m := by
    simp [slots, Fin.rev, m, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
    omega
  change (bitValue word).testBit _ = _
  rw [endianness, value_testBit _ _ (by rw [List.length_reverse, hl]; exact (slots a h (j,t,b)).isLt),
    List.getElem_reverse]
  have hidx : word.length-1-(slots a h (j,t,b)).val = j.val*cs.length+(2*t.val+b.val) := by
    rw [hl, hs, hc]
    dsimp [m] at *
    omega
  have hi : 2*t.val+b.val < cs.length := by rw [hc]; exact pairBound t b
  have result := flat_get a cs j (2*t.val+b.val) hi
  rw [show cs[2*t.val+b.val]? = _ from single_get x t b] at result
  simp only [Option.map_some, split, KernelSelectorAlign.get_ofFn] at result
  have hj : j.val*cs.length+(2*t.val+b.val) < word.length := by simpa only [hl,hc] using hm
  rw [List.getElem?_eq_getElem hj] at result
  simpa only [hidx] using Option.some.inj result

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The dyadic coefficient of one kernel row in the physical order of its
`2*h` bits per lane. -/
theorem packed_entry {a h : ℕ} (y x : Addr (a+1) h) :
    (↑(∏ t, ∏ j, pairEntry (y t j) (x t j)) : ℂ) =
      BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank y) (KernelScaleLayout.rank x) := by
  classical
  rw [fullFlat, ← (slots a h).prod_comp]
  simp only [Rat.cast_prod, bitPair, Fintype.prod_prod_type, testBit_rank]
  exact Finset.prod_comm

end
end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorWindow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric address of the emitted aligned XOR window

The low third of the native window is a scratch chunk. The high third is the
source and the middle third is the destination. The enclosing stream may have
arbitrary positive spectator strides and any number of leading rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorSweep

open Controlled Controlled.PositionProgram Controlled.PositionPreparation PhysicalWalshNode

/-- Source ordinal read by the emitted gate on one native row. -/
noncomputable def directedIndex (k : ℕ) (i : Fin (2^k)) : Fin (2^k) :=
  (BoxFin.addressDigits k).symm (directed (gate (k/3)) (BoxFin.addressDigits k i))

/-- Restrict a flat address to its window, preserving the full leading
ordinal and the low spectator remainder in the reconstructed read address. -/
noncomputable def directedRead (L suffix n : ℕ) : ℕ :=
  ((n/suffix/2^(3*L))*2^(3*L) +
    (directedIndex (3*L) ⟨n/suffix%2^(3*L),Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val)*suffix+n%suffix

open IntegerMultiplication.Adic IntegerMultiplication.Packed

end PhysicalWalsh.XorSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDusk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An aligned XOR on the original flat tape of fixed-point records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve XorSweep PhysicalWalshSwapCodec

/-- Physical rulers used before and after the window program. -/
noncomputable def duskHeader (h : Tree) (n s w : ℕ) :=
  Tree.fork (send (tally n,tally (s*(2*(w+1))))) (.fork h (send (tally (n*s),tally (2*(w+1)))))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeConjugate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing an arbitrary axis XOR through a fixed three-slot gate

Two whole-slot interchanges place the source and target at the prescribed
positions. Reversing the pair after the gate restores all spectator slots.
Each interchange acts on an entire equal-width window at once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Route
open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelScaleLayout

/-- Reorder the equal-width windows within the complete active part. -/
noncomputable def axes {a h : ℕ} (π : Equiv.Perm (Fin (a+1))) (x : Addr (a+1) h) : Addr (a+1) h :=
  fun j k => x j (π k)

end PhysicalWalshNode.Route

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorEnds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Termination of the compiled interior pass for arbitrary native clocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior
open PhysicalWalshCompileXorRoute PhysicalWalshCompile

/-- Resource bounds may depend on all input data. The command remains fixed. -/
noncomputable def Ends {I : Type} (c : Cmd) (q r : I → Tree) : Prop :=
  ∃ t s : I → ℕ, ClosedRuns c t s q r

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLowWalk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical elementary walker for all arities and ticket streams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileLowWalk
open IntegerMultiplication Code Strip Staff Carry Space PhysicalWalsh PhysicalWalshNode
open ElementaryGate (Bits2 natAction)

noncomputable def compact (t : Triple) := (Header.binary t.1,Header.binary t.2.1,Header.binary t.2.2)

variable {σ : Bits2 → Bits2}

noncomputable def tickets (t : World σ) := List.ofFn fun j => (Header.binary (t.P j),Header.binary (t.G j),Header.binary (t.B j))
noncomputable def rows (t : World σ) (j : ℕ) := (List.range t.count).map (Dusk.mark ∘ t.row j)

end PhysicalWalshCompileLowWalk

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeTrace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Keeping the recursive command on a descendant-closed family of shapes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
  (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)

/-- The same command executes every occupied root that fits the outer word width.
Its time recurrence charges exactly the number of child calls in its template. -/
noncomputable def NamedTrace (cmd : Cmd) : Prop :=
  let d := (spec hw p scan arena cost).restrict (withinWidth (a+1))
  ∃ C : ℕ, ∀ T S, d.Recurrence p.calls C T S →
    ∀ x env park b, DeckCap b park →
      BoundedFits env cmd (pile 0 (d.query x) park) (pile 0 (d.reply x) park)
        (T (d.world x)) (b + S (d.world x)) (S (d.world x))

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapIdle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing an empty interchange from a packed Walsh slot swap

The branch flag is computed from the unary width already in the compact
geometry. When neither wing contains a bit the underlying records retain
their physical order. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Space

noncomputable def value (t : Packet) := (t.geometry.header,(List.range t.geometry.grid.count).map t.bits)

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileRect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the named native rectangle to a Walsh packet

The header converts each spectator width to a list of binary radix rulers.
The underlying series is the physical ordinal stream, so the record data
passes directly to the native command. Empty wings use the identity branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileRect
open IntegerMultiplication Code Strip Strip.Dims Loom Adic PhysicalWalsh
open PhysicalWalshNode PhysicalWalshNode.SlotSwap
open GeneratorSyntax CommonRegisters Filter Space
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.SlotSwap (value)

noncomputable def native (x : SlotSwap.Packet) : InterchangeROMBinary.Packet where
  P := field 2 x.geometry.pre
  G := field 2 x.geometry.gap
  B := []
  n := x.geometry.wing
  w := x.width
  admissible d mem := by
    simp only [List.append_nil,List.mem_append] at mem
    obtain ⟨lo,hi⟩ : 2 ≤ d ∧ d ≤ 2 := mem.elim (ivory (by decide) d) (ivory (by decide) d)
    exact ⟨lo,hi.trans Net.Shuttle.base_large.le⟩
  bits a := x.bits (x.geometry.grid.index a).val
  exactWidth _ := x.exactWidth _

noncomputable abbrev GeometryWire := Tally × Tally × Tally
noncomputable abbrev Wire := GeometryWire × List (List Bool)

noncomputable def nativeHeader (h : GeometryWire) : InterchangeROMBinary.Header :=
  (h.2.2,h.1.map (fun _ => tally 2),h.2.1.map (fun _ => tally 2),[])

noncomputable def prep (z : Wire) := (nativeHeader z.1,z.2)
noncomputable def flag (z : Wire) := (z.1.2.2.isEmpty,z)

end PhysicalWalshCompileRect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem kernel_cast {a h : ℕ} (y x : Addr (a+1) h) :
    (↑(Plan.walshMatrix (a+1) h y x) : ℂ) =
      BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank y) (KernelScaleLayout.rank x) :=
  FlatWalshKernel.packed_entry y x

theorem even_unitary (h : ℕ) :
    (BoxFin.flatWalsh (Finset.univ : Finset (Fin (2*h))))ᴴ * BoxFin.flatWalsh Finset.univ = 1 := by
  classical
  let A := Plan.walshMatrix (0+1) h
  let B := (Rat.castHom ℂ).mapMatrix A
  have symm : Bᴴ = B := by
    ext x y
    change star (↑(∏ t, ∏ j, pairEntry (y t j) (x t j)) : ℂ) =
      ↑(∏ t, ∏ j, pairEntry (x t j) (y t j))
    simp only [star_ratCast]
    congr 1
    simp only [pairEntry, mul_comm]
  have inv : B*B = 1 := by
    change (Rat.castHom ℂ).mapMatrix A * (Rat.castHom ℂ).mapMatrix A = 1
    have H := congrArg (fun m => (Rat.castHom ℂ).mapMatrix m) (Plan.walshMatrix_mul_self (0+1) h)
    exact ((Rat.castHom ℂ).mapMatrix.map_mul A A).symm.trans (H.trans ((Rat.castHom ℂ).mapMatrix.map_one))
  have unit : Bᴴ*B=1 := by rw [symm,inv]
  let e := KernelScaleLayout.addressEquiv 0 h
  have same : B.submatrix e e = BoxFin.flatWalsh Finset.univ := by
    ext y x
    change (↑(Plan.walshMatrix _ _ (e y) (e x)) : ℂ) = _
    rw [kernel_cast]
    change BoxFin.flatWalsh _ (KernelScaleLayout.rank (KernelScaleLayout.address _ _ y))
      (KernelScaleLayout.rank (KernelScaleLayout.address _ _ x)) = _
    rw [KernelScaleLayout.rank_address, KernelScaleLayout.rank_address]
  have transport (n : ℕ) (hn : n = (0+1)*(2*h)) :
      (BoxFin.flatWalsh (Finset.univ : Finset (Fin n)))ᴴ * BoxFin.flatWalsh Finset.univ = 1 := by
    subst n
    simpa only [same] using ProductRecovery.unitary_reindex e B unit
  exact transport _ (by omega)

theorem block_unitary (A : ℕ) (s : Shape) : (block A s)ᴴ * block A s = 1 := by
  let M := BoxFin.flatWalsh (Finset.univ : Finset (Fin (grow A s.level)))
  have hu : Mᴴ*M=1 := even_unitary (A^s.level)
  rw [block, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul,
    hu, one_kronecker_one]

noncomputable def nodeIsometry (A : ℕ) (s : Shape) :
    EuclideanSpace ℂ (Fin (count A s)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (count A s)) :=
  matrixIsometry _ (ProductRecovery.unitary_reindex (ordinal A s).symm _ (block_unitary A s))

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal coordinates of the physical odd Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication FixedPoint ButterflyTask FlatWalshNode
variable {k : ℕ}

theorem input_words (hk : 1 ≤ k) (x : Fin (2^k) → Record k) :
    arrayWords (x ∘ pack hk) = (List.ofFn x).map Dusk.mark := by
  rw [arrayWords, List.flatMap_def, List.map_ofFn, List.ofFn_congr (span hk).symm, List.ofFn_mul]
  rw [← List.ofFn_id, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, id_eq, List.ofFn_succ, List.ofFn_zero]
  congr 2 <;> try apply congrArg Dusk.mark
  all_goals
    apply congrArg x
    apply Fin.ext
    simp [pack_val, Nat.mul_comm]

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open IntegerMultiplication Code Space FixedPoint Matrix

noncomputable def time (k : ℕ) := 2^k*GridTask.recordCost k

noncomputable def annotate (p : (Tally × Tally) × List Dusk.Pair) :=
  ((Carry.half p.1.2).2,(p.2,p.1.1))

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrouped
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end ordered selected-Walsh traversal

A compact `(k,s)` control word and the original records enter the program.
It emits the grid width, pads spectator rows, executes the even pieces, removes
padding, and conditionally computes the normalized final one-bit butterfly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space FixedPoint KernelPass

noncomputable def repeatWidth : ℕ → Tally → Tally
  | 0, _ => tally 5
  | n+1, k => k ++ repeatWidth n k

theorem width_eq (n k : ℕ) : repeatWidth n (tally k) = tally (n*k+5) := by
  induction n with
  | zero => simp [repeatWidth]
  | succ n ih =>
    change tally k ++ repeatWidth n (tally k) = _
    rw [ih]
    change List.replicate k () ++ List.replicate (n*k+5) () = List.replicate ((n+1)*k+5) ()
    rw [← List.replicate_add,Nat.succ_mul]; congr 1; omega

noncomputable def prepareWidth (p : Tally × Tally) := (p,repeatWidth 96 p.1)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedFixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands on the boundary of the grouped Walsh sweep

The six record operations use one command each across all widths, arities
and input arrays. The proofs instantiate each operation on its full input
type before specializing the resource bound to a caller.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint
open EffectiveBoundedTask (Runs)

noncomputable abbrev Header := (Tally × Tally) × Tally
noncomputable abbrev Row := List Dusk.Pair

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open IntegerMultiplication Code Space Staff Strip Carry CommonRegisters GeneratorSyntax EffectiveBoundedTask
open PaddingHeader (extra)

noncomputable def params (v : Descriptor) := (tally v.A,tally v.W)
noncomputable def widths (v : Descriptor) := (tally v.k,tally v.s)

noncomputable def marks (v : Input) := v.xs.map Dusk.mark
noncomputable def start (v : Input) := (widths v.toDescriptor,marks v)
noncomputable def stop (v : Input) := (tally (num v.toDescriptor),Padding.padded (surplus v.toDescriptor) v.xs)

noncomputable def associate (v : (Tally × Tally) × (Tally × Tally) × List Dusk.Pair) :=
  ((v.1,v.2.1),v.2.2)

end PhysicalWalsh.PaddingCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective prefix extension and truncation for a Walsh lane

A shared program reads the radix and fanout beside the node descriptor,
computes the exact two row counts in binary, and materializes the required
tallies. Specialization to a candidate writes just its two literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapPrefixCmd

open IntegerMultiplication Code Space Strip Carry Staff PhysicalWalsh
open CommonRegisters GeneratorSyntax

noncomputable abbrev Row := List Dusk.Pair
noncomputable abbrev T := Tally × Tally

noncomputable def associate (v : T × H × Row) := ((v.1,v.2.1),v.2.2)
noncomputable def separate (v : (H × T) × Row) := (v.1.1,(v.1.2,v.2))
noncomputable def keep (v : H × Tally × Row) := (v.1,v.2.2)
noncomputable def cut (v : H × T × Row) := v.2.2.take v.2.1.2.length

end PhysicalWalshNode.SwapPrefixCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorCanonical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical opcode commands on the actual XOR payload series

The fixed prefix computes a unary width and an opcode from the caller's
descriptor. The canonical command then sees the same serialized record
bits in the order of the actual payload series.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed Controlled Controlled.PositionProgram NamedPacked

theorem timesAt {I : Type} {c : Cmd} {a b : I → ℝ} {u v : I → Tree}
    (h : CarriesAt c a u v) (hb : ∀ i,1≤b i) (C : ℕ) (scale : ∀ i,a i≤(C:ℝ)*b i) :
    CarriesAt c b u v := by
  obtain ⟨t,run,D,cost⟩ := h.work
  refine ⟨hb,⟨t,run,D*C,fun i => ?_⟩,(h.forget.times hb C scale).small⟩
  exact (cost i).trans (by rw [Nat.cast_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (scale i) (Nat.cast_nonneg D))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorForestCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for the aligned XOR opcode schedule

A single header program prepares the annotated forest on the initial parameter
family. Every restricted call uses this same program and a three-register
tail loop around the supplied native opcode interpreter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Strip Space EffectiveBoundedTask CommonRegisters GeneratorSyntax
open Controlled Controlled.PositionPreparation Controlled.PositionProgram

namespace XorSweep

theorem boundedProgram_run {X : Type} {Y : X → Type} {cmd : Cmd} (k G : X → ℕ) (positive : ∀ x, 0 < G x)
    (key : X → Op → Tree) (box : (x : X) → ((Fin (k x) → Bool) → Y x) → Tree)
    (budget volume : X → ℕ) (charge : X → Op → ℕ)
    (stage : _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs cmd (fun j : (x : X) × {q // q ∈ program (k x/3) (G x)} × ((Fin (k x) → Bool) → Y x) => charge j.1 j.2.1)
      (fun j => volume j.1) (fun j => .fork (key j.1 j.2.1) (box j.1 j.2.2))
      (fun j => box j.1 (j.2.2 ∘ fun w => act (G j.1) w j.2.1)))
    (forest : ∀ x, (Task.forest (key x) (program (k x/3) (G x))).count ≤ volume x)
    (live : ∀ x f, (box x f).count ≤ volume x)
    (cost : ∀ x, ∀ q ∈ program (k x/3) (G x), charge x q + (key x q).count + 1 ≤ budget x) :
    _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs (RegisterTagFold.command cmd) (fun j : (x : X) × ((Fin (k x) → Bool) → Y x) => (4+3*G j.1)*budget j.1+1)
      (fun j => volume j.1)
      (fun j => .fork (Task.forest (key j.1) (program (k j.1/3) (G j.1))) (box j.1 j.2))
      (fun j => box j.1 (j.2 ∘ directed (gate (k j.1/3)))) := by
  have run := boundedSchedule_run (fun x => program (k x/3) (G x)) key box (fun x f q => f ∘ fun w => act (G x) w q)
    charge budget volume stage forest live cost
  exact Runs.explicit_conform
    (Runs.explicit_mono run (fun j => Nat.succ_le_succ (Nat.mul_le_mul_right _ (program_length _ _))) (fun _ => le_rfl))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun j => congrArg (box j.1) (program_rows (positive j.1) j.2))

end XorSweep

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete opcode-indexed phase rows on the guarded convolution grid -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry Dusk ShortFourier AxisWord FixedPoint

noncomputable def SlotQuery.coefficient (q : SlotQuery) : ℂ :=
  adjointValue q.adj (slotPhase q.axis q.width q.tag q.arg q.address)

attribute [local irreducible] componentBits fractionBits guardedK Prepared

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlacedSlot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase queries in a borrowing batch on a padded physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Code.Task Strip Staff Carry Grid Dusk ShortFourier AxisWord SynchronizedBorrowing

noncomputable def placedCoefficient (q : SlotQuery) (start count row col : ℕ) : ℂ :=
  if col < q.axis then
    (lookupRank start count q.axis (2^q.width) (row*q.axis+col)).elim 1
      (fun entry ↦ (q.atFlat entry.2).coefficient)
  else 1

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchPhaseRead
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2))

/-- Apply the two scalar readout formulas at valid local axis and batch fields. -/
noncomputable def typedPhase (precision : ℕ) (i : Fin m) (b : Fin 15) (x : Inst) (t : Tally) (p : Address a c) : ℂ :=
  let B := fiberCount a c i
  let pos := axisLayout a c spectator i p
  let q := SlotQuery.fromInst (a i) (k i) precision x
  phaseField t.length (size B b * 2^k i) (bits p).1 (bits p).2
    (placedCoefficient q (first B b) (size B b) pos.1.val (finSumFinEquiv pos.2).val)

/-- Query the local coefficient in the concrete descriptor. -/
noncomputable def phaseAt (precision : ℕ) (z : SlotDescriptor) (p : Address a c) : ℂ :=
  if hi : z.1.1.length < m then
    if hb : z.1.2.1.length < 15 then
      typedPhase a c k spectator bits precision ⟨z.1.1.length,hi⟩ ⟨z.1.2.1.length,hb⟩ z.1.2.2 z.2 p
    else 1
  else 1

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridInstruction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a given synchronized phase gate on its physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff BoxFin SynchronizedBlocks SynchronizedBorrowing
open ShortFourier ShortFourier.BatchWord ShortFourier.AxisWord

variable {k l : ℕ} {b : List (ℕ × ℕ)}

/-- Value of the phase gate at the canonical physical address of this block,
after interpreting the program's current axis and borrowing batch. -/
noncomputable def instructionPhase (hb : BoxShape.Valid k l b) (j : Fin (b.length/4)) (t : Fin (count j))
    (batch : Fin 15) (op : Inst) (bits : ℕ) (x : BlockAddress (BoxAxis b) j) : ℂ :=
  letI := modulus_neZero hb
  let a u := BoxFin.modulus b (axis j u)
  let c u := padding b (axis j u)
  let B := Fintype.card (Spectators a c t)
  let y := axisLayout a c (blockSpectators hb j) t x
  placedCoefficient (SlotQuery.ofInstruction (a t) bits op (selectedPos hb j t))
    (first B batch) (SynchronizedBorrowing.size B batch) y.1.val (finSumFinEquiv y.2).val

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualBlockPhase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a phase for an actual local descriptor and packed address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry BoxFin SynchronizedBlocks ShortFourier ShortFourier.BatchWord

/-- The scalar physically selected at one local address of the indicated coprime-box block. -/
noncomputable def actualBlockPhase {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
    (j : Fin (box.length/4)) (precision : ℕ) (z : SlotDescriptor) (x : BlockAddress (BoxAxis box) j) : ℂ :=
  letI := modulus_neZero hb
  let a u := BoxFin.modulus box (axis j u)
  let c u := padding box (axis j u)
  phaseAt a c (fun u => paddedLog (a u)) (blockSpectators hb j) (numberedBits hb j) precision z x

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution of a prefix-table pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

/-- Physical word streams read by the table-expansion program. The local
coefficient records include the shift ruler needed by the product. -/
noncomputable def tableWords {w : ℕ} (f : ℕ) (t : List (Dusk.Grain w)) : List Grid.Orb :=
  t.map fun y => (tally f, Dusk.mark y)

noncomputable def prefixWords {w : ℕ} (s : List (Dusk.Grain w)) : List Dusk.Pair := s.map Dusk.mark

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTableInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From raw local coefficient tables to the phase-extension input

The packet contains two unary rulers followed by the ordered list of raw
coefficient tables. The program copies the fractional ruler into each local
coefficient and constructs the one-element prefix containing the fixed-point
encoding of one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

/-- The preparation protocol reads both rulers once from its packet. -/
noncomputable abbrev RawPhasePacket := (Tally × Tally) × List (List Dusk.Pair)

noncomputable def seededPacket (p : RawPhasePacket) :=
  ((p.1.1, p.2), [encodeDigit ([true], p.1)])

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualPhasePass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of a generated synchronized phase row on the canonical full array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin SynchronizedBlocks PhaseTable ShortFourier
  ShortFourier.BatchWord

/-- The diagonal read from this block and row of the generated physical
schedule, including missing block actions and the global direction bit. -/
noncomputable def scheduledBlockPhase {k : ℕ} (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (inverse : Bool) (stage : ℕ) (j : Fin ((CoprimeBox.box k).length/4))
    (x : BlockAddress (BoxAxis (CoprimeBox.box k)) j) : ℂ :=
  let query := directedQuery (directedPlan (inverse,tally k)) stage j.val
  adjointValue query.1 (query.2.elim 1 (fun z ↦ actualBlockPhase h j (70*guardedK k+3) z x))

attribute [local irreducible] componentBits fractionBits guardedK Prepared Nat.clog

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev NodeAddress (a : ℕ) (s : Shape) := Addr (a+1) ((a+1)^(s.level-1))

/-- Ordinal in a lane, with one group of active addresses for each prefix. -/
noncomputable def rowPos (a : ℕ) (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) : ℕ :=
  (g*axisSize a s + (KernelScaleLayout.rank u).val)*s.suff+t.val

noncomputable def rect (a W : ℕ) (s : Shape) :
    ((Fin (groups W s) × Fin W × Fin s.suff) × NodeAddress a s) ≃
      ((Fin (groups W s) × Fin W) × (Fin (axisSize a s) × Fin s.suff)) where
  toFun x := ((x.1.1,x.1.2.1), (KernelScaleLayout.rank x.2,x.1.2.2))
  invFun x := ((x.1.1,x.1.2,x.2.2), KernelScaleLayout.address a _ x.2.1)
  left_inv _ := by simp only [KernelScaleLayout.address_rank]
  right_inv x := by
    rcases x with ⟨⟨g,b⟩,n,t⟩
    change ((g,b), KernelScaleLayout.rank (KernelScaleLayout.address a ((a+1)^(s.level-1)) n),t) = _
    rw [KernelScaleLayout.rank_address (a := a) (h := (a+1)^(s.level-1)) n]

/-- Group, lane, trailing spectator and all active paired kernel coordinates. -/
noncomputable def chart (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) :
    Fin (count (a+1) s) ≃ (Fin (groups W s) × Fin W × Fin s.suff) × NodeAddress a s :=
  ((((rect a W s).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by rw [count, groups_mul hl hd, inner_eq a s hl]))).symm

noncomputable def laneRect (a W : ℕ) (s : Shape) :
    ((Fin (groups W s) × Fin s.suff) × NodeAddress a s) ≃
      (Fin (groups W s) × (Fin (axisSize a s) × Fin s.suff)) where
  toFun x := (x.1.1, KernelScaleLayout.rank x.2, x.1.2)
  invFun x := ((x.1,x.2.2), KernelScaleLayout.address a _ x.2.1)
  left_inv _ := by simp only [KernelScaleLayout.address_rank]
  right_inv x := by
    rcases x with ⟨g,n,t⟩
    change (g, KernelScaleLayout.rank (KernelScaleLayout.address a ((a+1)^(s.level-1)) n),t) = _
    rw [KernelScaleLayout.rank_address (a := a) (h := (a+1)^(s.level-1)) n]

/-- Restriction of the physical array layout to any particular batch lane. -/
noncomputable def laneChart (a W : ℕ) (s : Shape) (hl : 0 < s.level) :
    Fin (groups W s * PhysicalWalshNode.inner (a+1) s) ≃
      (Fin (groups W s) × Fin s.suff) × NodeAddress a s :=
  ((((laneRect a W s).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by rw [inner_eq a s hl]))).symm

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ideal row operations corresponding to the recursive evaluator

Each row is a physical ordinal function. Only its finite initial range belongs
to a packet. The numerical norm below reads exactly that range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

noncomputable def idealOps (a W : ℕ) (child : Fin (a+1) → Shape → IdealRow → IdealRow) : Ops (a+1) idealLayout where
  mix c _ x b n := ∑ j, (value (c b j) : ℂ) * x j n
  xor g s y := y ∘ xorIndex a g s
  scale _ test table s y n :=
    (value (table (KernelScaleBank.signature (coords a W) test s n)) : ℂ) * y n
  child := child

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshLaneNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean norms of the physical split and reassembled Walsh banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open PhysicalWalshNode

noncomputable def bankChart (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) :
    Fin (count (a+1) s) ≃ Fin W × Fin (laneCount a W s) :=
  (chart a W s hl hd).trans (regroup (laneChart a W s hl))

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodePlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a physical row plan to a kernel address fiber

The output at fixed spectator coordinates is the complex extension of
the plan's rational matrix. Sequential and parallel composition use
the same row ordering as the physical interpreter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FlatWalshNode

open IntegerMultiplication Matrix Finset PhysicalWalsh PhysicalWalshNode KernelPass

/-- The rational plan matrix acting on complex-valued entries in its row bank. -/
noncomputable def complexAt {A i o : ℕ} (p : Plan A i o) (h : ℕ)
    (x : Fin i → Addr A h → ℂ) : Fin o → Addr A h → ℂ :=
  Function.curry (((p.eval h).map (algebraMap ℚ ℂ)).mulVec (Function.uncurry x))

end FlatWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeChild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring the recursive numerical guarantee to a child instruction

The exact transform on the child's selected coordinates is an isometry. Its
error on its own decoded input is charged once. Previously accumulated input
error passes through with gain one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid FlatWalshNode

/-- A whole child has a committed absolute rounding budget on its own decoded
input. The budget for intermediate row sizes is shared with its caller. -/
noncomputable def NodeAccurate {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (frac : ℕ) (s : Shape)
    (R T err : ℝ) : Prop :=
  ∀ (x : Data s) (M : ℝ), ‖nodeValues (a+1) frac s x‖ ≤ M → R*(M+1) ≤ T →
    Good hW plan s x ∧ ‖nodeValues (a+1) frac s (run hW plan s x) - nodeTarget (a+1) frac s x‖ ≤ err

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanXor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-lane isometry for the physical XOR instruction

The physical ordinal permutation fixes the spectator fields and changes the
active paired columns by an involution. Reindexing the finite row therefore
preserves its Euclidean norm and the error from an ideal row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass PhysicalWalsh FlatWalshNode
noncomputable section

theorem xorColumn_twice {A : ℕ} (gate : Fin A × Fin A) (x : Column A) :
    xorColumn gate (xorColumn gate x) = x := by
  funext i j
  by_cases hi : gate.1 ≠ gate.2 ∧ i = gate.1
  · simp [xorColumn, hi, hi.1.symm, add_assoc, ZModModule.add_self]
  · simp [xorColumn, hi]

noncomputable def xorAddress (a : ℕ) (s : Shape) (gate : Fin (a+1) × Fin (a+1)) :
    Equiv.Perm (NodeAddress a s) where
  toFun u := xorColumn gate ∘ u
  invFun u := xorColumn gate ∘ u
  left_inv u := funext fun j => xorColumn_twice gate (u j)
  right_inv u := funext fun j => xorColumn_twice gate (u j)

/-- The address gate on the exact finite ordinal interval stored in a lane. -/
noncomputable def xorLanePerm (a W : ℕ) (s : Shape) (hl : 0 < s.level) (gate : Fin (a+1) × Fin (a+1)) :
    Equiv.Perm (Fin (laneCount a W s)) :=
  (laneChart a W s hl).trans ((Equiv.prodCongr (Equiv.refl _) (xorAddress a s gate)).trans
    (laneChart a W s hl).symm)

noncomputable def xorLaneIsometry (a W : ℕ) (s : Shape) (hl : 0 < s.level) (gate : Fin (a+1) × Fin (a+1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (xorLanePerm a W s hl gate).symm

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodePlanStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One recursive template with all of its actual guarded leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open KernelPass PhysicalWalsh PhysicalWalshGrid

/-- Unitary child and permutation leaves propagate earlier input error with
gain one. The nonunitary rational leaves use their explicit dyadic row sums. -/
noncomputable def coefficientFactor {a : ℕ} : LeafFactor (a+1)
  | _, _, .mix c => mixGain c
  | _, _, .scale _ _ c => KernelScaleNorm.gain c
  | _, _, _ => 0

noncomputable def templateFactor {a i o : ℕ} (p : Plan (a+1) i o) : ℕ := numericalFactor coefficientFactor p

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual recursive node is ready and computes the normalized Walsh map

Induction is on the exponent of the selected piece. The template works on
the actual rounded banks produced by its preceding instructions. Its children
are complete normalized transforms, so earlier perturbations enter their
error budgets with coefficient one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh FlatWalshNode

noncomputable def recursionFactor {a W : ℕ} (plan : Plan (a+1) W W) := (W+2)*(templateFactor plan+2)

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveFactor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable numerical error budget from the raw template

Each opcode receives an integer bound from its declared bank sizes and its
literal signed numerators. The product of these bounds controls the decoded
template, including malformed syntax and the parser's default zero bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass KernelPass.ComputableSyntax KernelComputableDyadic PhysicalWalsh PhysicalWalshGrid

noncomputable def score {a : ℕ} (p : Packed (a+1)) := p.i + templateFactor p.plan + 4

noncomputable def stackWeight {a : ℕ} (s : List (Packed (a+1))) := (s.map score).prod

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution from the phase ticket used by the layer interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin PhaseTable ShortFourier.BatchWord

/-- The kind tag of the indexed row, followed by its global width, execution
direction and matrix-list index, exactly as on the interpreter's ticket. -/
noncomputable def phaseStageTicket (k : ℕ) (inverse : Bool) (stage : ℕ)
    (inside : stage < (directedPlan (inverse,tally k)).length) :
    (Bool × Bool) × Tally × Bool × Tally :=
  ((directedPlan (inverse,tally k))[stage].2.1, tally k, inverse,tally stage)

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding along the generated list of even Walsh pieces

The numerical trajectory here is the same trajectory used by the physical
sweep. The prefix bound supplies each invocation's range hypothesis at its
actual rounded input and hence proves every reached representation guard.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode

noncomputable section

noncomputable def resizeIso (A N : ℕ) (s : Shape) (hc : count A s = N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) := hc ▸ nodeIsometry A s

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecursiveWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accuracy of the executed recursive Walsh stages at the multiplication grid

A node may contain more than one padded input array. The bound permits up to
`2^(2*k)` entries. The initial transform norm bound is `2^(13*k)` while a
later node may receive norm up to `2^(17*k)`. The depth threshold depends
only on the fixed Walsh template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open Filter FixedPoint KernelPass PhysicalWalsh

/-- Pointwise numerical certificate at address width `k`. -/
noncomputable def RunAccurateAt {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (k : ℕ) : Prop :=
  ∀ s : Shape, s.w = componentBits k → W^s.level ∣ s.pref →
      2^s.level ≤ k → count (a+1) s ≤ 2^(2*k) → ∀ x : Data s,
      ‖nodeValues (a+1) (fractionBits k) s x‖ ≤ (2:ℝ)^(17*k) →
        Good hW plan s x ∧
          ‖nodeValues (a+1) (fractionBits k) s (run hW plan s x) -
            nodeTarget (a+1) (fractionBits k) s x‖ ≤ 1/(2:ℝ)^(68*k)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceEstimate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Admissibility and error of the executed even Walsh schedule

The template and plan are fixed before the grid width is chosen. The uniform
threshold works for all selected widths and all represented padded inputs
in the multiplication transform's working range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces
open Filter IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode FixedPoint

noncomputable section

/-- Pointwise numerical certificate at address width `k`. -/
noncomputable def EvenAccurateAt {a W : ℕ} (ha : 1<a+1) (hw : 0<W) (plan : Plan (a+1) W W) (k : ℕ) : Prop :=
  ∀ s ≤ k, ∀ x : ℕ → Record k,
    let b := Root.mk k s (componentBits k) x
    let N := extent (a+1) W k s
    let start := decoded (fractionBits k) x
    ‖atWidth N start‖ ≤ (2:ℝ)^(13*k) →
    b.Feasible hw plan ha ∧ ‖atWidth N (evenTarget s start)‖ = ‖atWidth N start‖ ∧
      ‖atWidth N (decoded (fractionBits k)
        (b.stage hw plan (b.pieces (a:=a) hw).length)) - atWidth N (evenTarget s start)‖ ≤
        1/(2:ℝ)^(67*k)

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSqrtSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the square-root normalization from the input length

The box generator writes its ordered list of axis widths and moduli. A header
program converts the moduli to binary, multiplies them, and runs the fixed-point
square-root routine on the resulting integer.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code Carry Staff Strip Brief DigitPacking

noncomputable def volumeWord (axes : List (Tally × Tally)) : Bits.Word :=
  Carry.count [true] (axes.map fun p => born p.2.length)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSqrtRescale
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying a physically prepared scale to an address-ordered array

The length scan over the input array determines the number of copies of the
scale word. Their order matches the left operand of the pointwise product
command. The original input-width ruler is retained for the readout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code DigitPacking

/-- The exact finite record calculated by the square-root setup program. -/
noncomputable def directoryScale (k : ℕ) : Record k :=
  sqrtRecord (fractionBits k) (componentBits k) (directoryVolume k)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingBlocks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller runs between physical digit calls

The controller yields on the digit phase with the raw request in register one.
Once the callee has replaced it with a raw answer, the collect phase resumes
with the same parked record. The bounds below include the dispatch steps.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingBlocks

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkTask ChunkLoop ChunkDispatch
open ChunkPhases (input record digitQuery digitReply)
open Schoolbook (raw Segment)
open StagingPhases (Calls slot request)

noncomputable abbrev Block (d : ChunkControl.Driver) (x y : Config (StagingOpen.cmd d))
    (budget height : ℕ) : Prop :=
  ∃ ticks ≤ budget, Segment (StagingOpen.rule d) x ticks y height

end StagingBlocks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingControl
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

section Driver

open IntegerMultiplication.Code ChunkDispatch
open ChunkControl (Driver Phase)

variable (d : Driver)
local notation "cmd" => StagingOpen.cmd d

noncomputable abbrev rule := SM.toTM (StagingOpen.rule d)

/-- At launch only the input register has a nonzero bottom. -/
noncomputable def initialBottom (s : List Ltr) (j : Axis d) : ℤ :=
  if j = ChunkDispatch.output cmd then s.length else 0

end Driver

end StagingControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver Phase)
open Schoolbook (raw)

variable {I D : Type} (d : Driver)
noncomputable abbrev Axis (d : Driver) (I : Type) := StagingPorts.Bank (StagingControl.Axis d) I

noncomputable def fresh : Option I → Tape (StagingControl.Letter d) := fun _ => Tape.loaded none []

noncomputable def config {Q : Type} (R : ℕ) (x : Config (StagingControl.Letter d) Q (StagingControl.Axis d)) :
    Config (Letter d) Q (Axis d I) := ⟨x.pc,StagingPorts.marked R x.tape (fresh d)⟩

noncomputable def controller : Rule (Letter d) (StagingControl.State d) (Axis d I) :=
  StagingBank.rule StagingPorts.shelves (StagingPorts.markTrack id id) (StagingControl.rule d)

noncomputable def driver (digit : Rule (Letter d) D (Axis d I)) (beginDigit : D) :
    StagingCycle.Driver (Letter d) (StagingControl.State d) D (Axis d I) where
  controller := controller d
  digit := digit
  start := beginDigit
  resume := .inl (ChunkDispatch.start (StagingOpen.cmd d) .collect)
  paused := StagingControl.digit d

variable (C : ℕ) (m : Operands → Word) (p : Input)

noncomputable abbrev atEntry (f : Phase) (r : Reg Ltr) :=
  config (I:=I) d (radius C p.n) (StagingControl.entry d (StagingControl.initialBottom d (input p)) f r)

noncomputable abbrev initial := StagingCycle.controller (D := D) (atEntry (I:=I) d C p .load (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (input p)))

noncomputable abbrev final (result : List Ltr) := StagingCycle.controller (D := D)
  (config (I:=I) d (radius C p.n)
    (StagingControl.returned d (StagingControl.initialBottom d (input p)) .emit (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw result)))

noncomputable abbrev request (i : ℕ) := atEntry (I:=I) d C p .digit
  (StagingPhases.slot (p.bundle m i) (StagingPhases.request (digitQuery m p i)))

noncomputable abbrev reply (i : ℕ) := atEntry (I:=I) d C p .collect
  (StagingPhases.slot (p.bundle m i) ((digitReply m p i).map Ltr.bit))

/-- Exact bank contract for a single physical digit computation. -/
noncomputable def Call (digit : Rule (Letter d) D (Axis d I)) (beginDigit : D) (T i : ℕ) : Prop :=
  let R := radius C p.n
  ∃ q : D, ∃ t ≤ T, FencedRun digit (fun _ => -(R : ℤ)) (fun _ => R)
    ⟨beginDigit,(request d C m p i).tape⟩ t ⟨q,(reply d C m p i).tape⟩ ∧
    advance digit ⟨q,(reply d C m p i).tape⟩ = none

end StagingOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuterOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal output from the complete staged chunk controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuterOutput

open IntegerMultiplication TM Code Bits ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver)
open StagingOuter (Axis Letter)

variable {I D : Type} (d : Driver)

noncomputable def bit (b : Bool) : Letter d := plain d (some (Sum.inl (.bit b)))

noncomputable def decode (a : Letter d) : Option Bool :=
  match a.1.1 with
  | some (.inl (.bit b)) => some b
  | _ => none

noncomputable def source : Axis d I := .inl (ChunkDispatch.output (StagingOpen.cmd d))

noncomputable def rule [DecidableEq I] (digit : Rule (Letter d) D (Axis d I)) (start : D) :=
  StagingPublish.rule (StagingOuter.driver d digit start).rule (source d) (decode d) (bit d)

noncomputable abbrev initial (C : ℕ) (p : Input) :=
  StagingPublish.active (blank d) (StagingOuter.initial (D:=D) (I:=I) d C p)

end StagingOuterOutput

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProtection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open StagingOuter (Axis Letter)
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

noncomputable section

noncomputable abbrev State (d : Driver) (D : Type) := Bool × Option (StagingControl.State d ⊕ D)
noncomputable abbrev Tapes (d : Driver) (I : Type) := Option (Option (Axis d I))

variable {I D : Type} (d : Driver)

noncomputable def bit (b : Bool) : Cell d := Uniform.FenceInit.plain (StagingOuterOutput.bit d b)

noncomputable def clean (a : Cell d) : Cell d := Uniform.FenceInit.plain a.1

local instance axisFintype [Finite I] : Fintype (Axis d I) := Fintype.ofFinite _

variable [DecidableEq I] [Finite I]

noncomputable def rule (digit : Rule (Letter d) D (Axis d I)) (start : D) :
    Rule (Cell d) (State d D) (Tapes d I) :=
  ChunkWhole.Mirror.rule (clean d) none (Uniform.Fence.guard (StagingOuterOutput.rule d digit start))

/-- The source stream is arbitrary. Its symbols may describe a malformed
candidate. The input and workspace heads all begin at address zero. -/
noncomputable def unmarked (C n : ℕ) (s : List Ltr) :=
  StagingPublish.active (StagingOuterOutput.blank d)
    (StagingCycle.controller (D:=D) (StagingOuter.config (I:=I) d (StagingOuter.radius C n)
      (StagingControl.entry d (StagingControl.initialBottom d s) .load (Schoolbook.raw s))))

noncomputable def initial (C n : ℕ) (s : List Ltr) : Config (Cell d) (State d D) (Tapes d I) :=
  ChunkWhole.Mirror.pack (clean d) none (Uniform.Fence.marked (ChunkGuard.left (Rpub C n))
    (ChunkGuard.right (Rpub C n)) false (unmarked (D:=D) (I:=I) d C n s))

end
end StagingProtection

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFailure
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The first overflowing digit call in the physical controller

Each canonical digit request either returns its correct tapes inside the
fence or has an actual machine prefix reaching an exterior cell. Successful
earlier requests give a physical path to the first overflowing request.
A successful guarded halt therefore certifies all its digit calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFailure

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def Overflow (m : Rule A Q I) (R : ℕ) (x : Config A Q I) : Prop :=
  ∃ k z j, Trace (advance m) x k z ∧ ((z.tape j).pos < -(R : ℤ) ∨ (R : ℤ) < (z.tape j).pos)

open Code Bits ChunkTask ChunkLoop ChunkPhases StagingOuter
open ChunkControl (Driver)

variable {D : Type} (d : Driver) (C : ℕ) (m : Operands → Word) (p : Input)
    (digit : Rule (Letter d) D (Axis d I)) (start : D)

noncomputable abbrev BadCall (i : ℕ) :=
  Overflow digit (radius C p.n) ⟨start,(request d C m p i).tape⟩

end StagingFailure

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingLetters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller representations of the public digit ports

The controller's tree-node letter serves as the temporary sentinel. Its bit
and separator letters store the digit query directly. A returned public bit
stream is already the raw stack expected by the collection phase.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingLetters

open IntegerMultiplication TM Code Bits
open CommonAlphabet CommonAlphabet.Pipeline StagingPorts
open ChunkControl (Driver)
open ChunkTask (Input)
open ChunkLoop (Operands)
open ChunkPhases (digitQuery)

variable (d : Driver)

noncomputable def embed : Public.Letter → StagingControl.Letter d
  | none => none
  | some none => some (.inl .sep)
  | some (some b) => some (.inl (.bit b))

noncomputable def read : StagingControl.Letter d → Public.Letter
  | some (.inl .sep) => Public.sep
  | some (.inl (.bit b)) => Public.bit b
  | _ => none

noncomputable def encoding : Encoding (StagingControl.Letter d) where
  embed := embed d
  read := read d
  decode := by rintro (_|(_|b)) <;> rfl

@[simp] theorem embed_blank : (encoding d).embed none = none := rfl
@[simp] theorem embed_sep : (encoding d).embed Public.sep = some (.inl .sep) := rfl
@[simp] theorem embed_bit (b : Bool) : (encoding d).embed (Public.bit b) = some (.inl (.bit b)) := rfl

noncomputable def sentinel : StagingControl.Letter d := some (.inl .node)

theorem reserved : ∀ a, sentinel d ≠ (encoding d).embed a := by
  rintro (_|(_|b)) h <;> cases h

end StagingLetters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chunked multiplication over one fixed tape alphabet

The caller's finite tape alphabet is determined by its five fixed commands.
Any digit machine over the four public letters runs in the private bank,
independently of its finite control and of its original source alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProduct

open IntegerMultiplication Code Bits TM CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkLoop ChunkTask ChunkPhases

variable {I Q : Type} [Fintype I] [DecidableEq I]

noncomputable local instance instDecidableEqLetter (d : Driver) : DecidableEq (StagingControl.Letter d) := Classical.decEq _

noncomputable def digit (d : Driver) (g : Rule Public.Letter Q (Index I)) (q : Q) :=
  StagingDigit.rule (StagingOpen.one d) (StagingLetters.encoding d) (StagingLetters.sentinel d)
    (StagingLetters.reserved d) g q

end StagingProduct

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite, fenced physical candidates on a shared alphabet and tape bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProduct

open IntegerMultiplication Code Bits TM CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkLoop ChunkTask ChunkPhases Filter

variable {I Q : Type} [Fintype I] [DecidableEq I]

noncomputable local instance instDecidableEqLetter_1 (d : Driver) : DecidableEq (StagingControl.Letter d) := Classical.decEq _

noncomputable def guarded (d : Driver) (g : Rule Public.Letter Q (Index I)) (q : Q) :=
  StagingProtection.rule d (digit d g q) StagingDigit.start

/-- A successful complete execution of the guarded, clean-output multiplier. -/
noncomputable def Returns (d : Driver) (C : ℕ) (m : Operands → Word)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (p : ChunkTask.Input) (t : ℕ) : Prop :=
  ∃ y, Trace (advance (guarded d g q)) (StagingProtection.initial d C p.n (input p)) t y ∧
    advance (guarded d g q) y = none ∧ y.pc.1 = false ∧
    whole (StagingProtection.blank d) ((answer m p).map (StagingProtection.bit d)) (y.tape none)

end StagingProduct

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStaged
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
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

noncomputable abbrev states (q : ∀ j, CNumbering (Q j)) (j : ℕ) :
    CNumbering (StagingProtection.State d (StagingDigit.PC (Q j) I)) :=
  CNumbering.bool.prod (((num (StagingControl.State d)).sum (StagedDigit.states q j)).option)

noncomputable def entry (Q : Type) : StagingProtection.State d (StagingDigit.PC Q I) :=
  (false,some (.inl (.inl (ChunkDispatch.start (StagingOpen.cmd d) .load))))

omit [Fintype I] [DecidableEq I] in
@[simp] theorem entry_eq (Q : Type) (C n : ℕ) (s : List Code.Ltr) :
    (StagingProtection.initial (D:=StagingDigit.PC Q I) (I:=I) d C n s).pc = entry (I:=I) d Q := rfl

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

section Product
open CommonAlphabet CommonAlphabet.Pipeline Code Bits ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver)

variable [Fintype I] [DecidableEq I]

/-- The finite controls of the guarded loop and of the successful-only loop coincide. -/
noncomputable def successful (d : Driver) (g : Rule Public.Letter Q (Index I)) (q : Q) :=
  rule Prod.fst (StagingProduct.guarded d g q)

end Product
end StagingReject

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedAttempt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows and emitted ROMs for complete split attempts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open CommonAlphabet IntegerMultiplication TM
variable {A I : Type} {Q : ℕ → Type}

namespace Staged
open ChunkControl
noncomputable section

variable [Fintype I] [DecidableEq I] (d : Driver)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

noncomputable abbrev axes (d : Driver) (I : Type) := Pipeline.Index (StagingProtection.Tapes d I)
noncomputable abbrev tapeNum (d : Driver) (I : Type) [Fintype I] : CommonAlphabet.CNumbering (axes d I) :=
  CNumbering.publicIndex (num (StagingOuter.Axis d I)).option.option

end
end Staged
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerialize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serializing public operands for a fixed staged split

The two tapes contain the literal source and the future serialized register,
respectively. An in-control counter first scans the left operand through the
split threshold. Only a successful check starts emitting the tally header.
Both heads return to zero before the staged controller receives its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (pair)
open ChunkControl (Driver)
open StagingProtection (Cell blank)
open ChunkTask (Input)

variable (d : Driver)

noncomputable def raw (x y : Word) : List Ltr := x.map Ltr.bit ++ .sep :: y.map Ltr.bit

noncomputable def header (k : ℕ) : List Ltr := .node :: (send (tally k)).spell ++ [.node]

@[simp] theorem header_length (k : ℕ) : (header k).length = 2*k+3 := by
  simp only [header,List.length_cons,List.length_append,Tree.spell_length]
  change size (tally k) + 1 + 1 = _
  rw [size_tally,tally_length]

@[simp] theorem body_length (w : Word) : (body w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons a t ih => simp only [body,List.length_cons,ih]; omega

noncomputable section
inductive Phase (k : ℕ)
  | check (j : Fin (2^k))
  | turn | back | header (j : Fin (StagingSerialize.header k).length)
  | scan | payload (b : Bool) | returnIn | returnOut | ready | rejected
  deriving Fintype, DecidableEq
end

noncomputable def checkAt (k j : ℕ) : Phase k := atIndex (2^k) .check .turn j
noncomputable def headerAt (k j : ℕ) : Phase k := atIndex (header k).length .header .scan j

noncomputable def start (k : ℕ) : Phase k := checkAt k 0

/-- All table entries depend computably on the fixed split exponent. The
threshold counter changes state on each right move and uses no scratch tape. -/
noncomputable def rule (k : ℕ) : Rule (Cell d) (Phase k) Bool := fun q h =>
  let keep (q' : Phase k) (s o : Move) := some (q',pair (h false,s) (h true,o))
  let emit (q' : Phase k) (s o : Move) (v : Ltr) := some (q',pair (h false,s) (put d v,o))
  match q with
  | .check j => match read d (h false) with
    | some (.bit _) => keep (checkAt k (j.val+1)) .right .stay
    | _ => keep .rejected .stay .stay
  | .turn => keep .back .left .stay
  | .back => if (read d (h false)).isSome then keep .back .left .stay
    else keep (headerAt k 0) .right .stay
  | .header j => emit (headerAt k (j.val+1)) .stay .right (header k)[j]
  | .scan => match read d (h false) with
    | some (.bit b) => emit (.payload b) .right .right .node
    | some .sep => emit .scan .right .right (.bit false)
    | some .node => keep .rejected .stay .stay
    | none => emit .returnIn .left .stay (.bit false)
  | .payload b => emit .scan .stay .right (.bit b)
  | .returnIn => if (read d (h false)).isSome then keep .returnIn .left .stay
    else keep .returnOut .right .stay
  | .returnOut => if (read d (h true)).isSome then keep .returnOut .stay .left
    else keep .ready .stay .right
  | .ready | .rejected => none

noncomputable def tapes (x y : Word) (out : List Ltr) : Bool → Tape (Cell d) :=
  pair (Tape.loaded (blank d) ((raw x y).map (put d)))
    (Tape.loaded (blank d) (out.map (put d)))

noncomputable def initial (k : ℕ) (x y : Word) : Config (Cell d) (Phase k) Bool :=
  ⟨start k, tapes d x y []⟩

noncomputable def ready (p : Input) : Config (Cell d) (Phase p.k) Bool :=
  ⟨.ready,tapes d p.x p.y (ChunkPhases.input p)⟩

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsStates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State addresses of the two-tape staged operand serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open CommonAlphabet StagingSerialize

noncomputable def fixedPhase (k : ℕ) : Fin 9 → Phase k
  | 0 => .turn
  | 1 => .back
  | 2 => .scan
  | 3 => .payload false
  | 4 => .payload true
  | 5 => .returnIn
  | 6 => .returnOut
  | 7 => .ready
  | 8 => .rejected

noncomputable def split (k : ℕ) : Phase k ≃ (Fin 9 ⊕ Fin (2^k) ⊕ Fin (header k).length) where
  toFun
    | .turn => .inl 0
    | .back => .inl 1
    | .scan => .inl 2
    | .payload false => .inl 3
    | .payload true => .inl 4
    | .returnIn => .inl 5
    | .returnOut => .inl 6
    | .ready => .inl 7
    | .rejected => .inl 8
    | .check j => .inr (.inl j)
    | .header j => .inr (.inr j)
  invFun
    | .inl j => fixedPhase k j
    | .inr (.inl j) => .check j
    | .inr (.inr j) => .header j
  left_inv := by intro q; cases q <;> first | rfl | (rename_i b; cases b <;> rfl)
  right_inv := by
    rintro (j|j|j)
    · fin_cases j <;> rfl
    · rfl
    · rfl

noncomputable def states (k : ℕ) : CommonAlphabet.CNumbering (Phase k) :=
  CNumbering.ofEquiv (split k) ((CNumbering.fin 9).sum
    ((CNumbering.fin (2^k)).sum (CNumbering.fin (header k).length)))

noncomputable abbrev rank {k : ℕ} (q : Phase k) : ℕ := ((states k).equiv q).val

@[simp] theorem rank_turn (k : ℕ) : rank (.turn : Phase k) = 0 := rfl
@[simp] theorem rank_back (k : ℕ) : rank (.back : Phase k) = 1 := rfl
@[simp] theorem rank_scan (k : ℕ) : rank (.scan : Phase k) = 2 := rfl
@[simp] theorem rank_payload_false (k : ℕ) : rank (.payload false : Phase k) = 3 := rfl
@[simp] theorem rank_payload_true (k : ℕ) : rank (.payload true : Phase k) = 4 := rfl
@[simp] theorem rank_returnIn (k : ℕ) : rank (.returnIn : Phase k) = 5 := rfl
@[simp] theorem rank_returnOut (k : ℕ) : rank (.returnOut : Phase k) = 6 := rfl
@[simp] theorem rank_ready (k : ℕ) : rank (.ready : Phase k) = 7 := rfl
@[simp] theorem rank_rejected (k : ℕ) : rank (.rejected : Phase k) = 8 := rfl
@[simp] theorem rank_check {k : ℕ} (j : Fin (2^k)) : rank (.check j) = 9+j.val := rfl
@[simp] theorem rank_header {k : ℕ} (j : Fin (header k).length) :
    rank (.header j) = 9+2^k+j.val := by change 9+(2^k+j.val) = _; omega

@[simp] theorem rank_checkAt (k j : ℕ) : rank (checkAt k j) = if j < 2^k then 9+j else 0 := by
  unfold checkAt atIndex
  split <;> simp_all

@[simp] theorem rank_headerAt (k j : ℕ) :
    rank (headerAt k j) = if j < 2*k+3 then 9+2^k+j else 2 := by
  unfold headerAt atIndex
  split <;> rename_i h <;> rw [header_length] at h <;> simp [h]

@[simp] theorem rank_start (k : ℕ) : rank (StagingSerialize.start k) = 9 := by
  simp [StagingSerialize.start]

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute contents and the streaming write instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)
open StagingProtection (Cell blank)

variable (d : Driver)

noncomputable def content (s : List Ltr) : ℤ → Cell d := Expand.word (blank d) (s.map (put d))

@[simp] theorem content_nil : content d [] = fun _ => blank d := by
  funext i
  cases i <;> simp [content,Expand.word,Tape.absolute,Tape.loaded]

@[simp] theorem at_zero (s : List Ltr) :
    Reset.atHead 0 (content d s) = Tape.loaded (blank d) (s.map (put d)) := by
  simp [Reset.atHead,content,Expand.word,Tape.absolute,Tape.loaded]

@[simp] theorem content_neg (s : List Ltr) : content d s (-1) = blank d := rfl

noncomputable def cursor {k : ℕ} (q : Phase k) (before after out : List Ltr) :=
  cfg q (before.length : ℤ) (out.length : ℤ) (content d (before++after)) (content d out)

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeBody
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite header and streaming word encoder -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open StagingProtection (Cell blank)
open ChunkControl (Driver)

variable (d : Driver) (k : ℕ)

noncomputable def pairs : Word → List Ltr
  | [] => []
  | b :: t => .node :: .bit b :: pairs t

@[simp] theorem pairs_term (x : Word) : pairs x ++ [.bit false] = body x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [pairs,body,ih]

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeRewind
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning the two serialization heads to their literal starting cells -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)

variable (d : Driver) (k : ℕ)

noncomputable def backIn (k : ℕ) (checking : Bool) : Phase k := if checking then .back else .returnIn

noncomputable def endedIn (k : ℕ) (checking : Bool) : Phase k :=
  if checking then headerAt k 0 else .returnOut

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeCheck
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-split eligibility and early rejection -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)

variable (d : Driver) (k : ℕ)

noncomputable def rejected (x y : Word) : Config (StagingProtection.Cell d) (Phase k) Bool :=
  cfg .rejected x.length 0 (content d (raw x y)) (content d [])

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingMarks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous installation of the two fence layers

The width tape is read-only. The marked work tapes comprise the staged bank
and its publication tape. Only the former receives an inner reset fence and
an origin mark. One stationary transition installs the origins; the existing
width sweep installs all inner and outer endpoint markers together.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingMarks

open IntegerMultiplication TM Code
open ChunkControl (Driver)
open StagingControl (Letter)
open StagingProtection (Cell)

variable {I : Type} (d : Driver)

noncomputable abbrev J (d : Driver) (I : Type) := Option (StagingOuter.Axis d I)
noncomputable abbrev W (d : Driver) (I : Type) := Option (J d I)

noncomputable def inner : W d I → Bool
  | some (some _) => true
  | _ => false

noncomputable def plain (a : Letter d) : Cell d := Uniform.FenceInit.plain (StagingOuterOutput.plain d a)

noncomputable def track (deep : Bool) : StagingBank.Track (Uniform.Fence.Symbol (Letter d)) (Cell d) where
  read a := (a.1.1.1,a.2)
  write a v := (((v.1,if deep then v.2 else (false,false)),a.1.2),v.2)

noncomputable def frame (deep : Bool) : StagingBank.Frame (track d deep) (W d I) where
  offset _ := 0
  enc _ z v := (((v.1,if deep then v.2 else (false,false)),deep && decide (z=0)),v.2)
  read_enc _ _ _ := rfl
  write_enc _ _ _ _ := rfl

noncomputable def image {Q : Type} (x : Config (Uniform.Fence.Symbol (Letter d)) Q (W d I)) :
    Config (Cell d) (Option Q) (W d I) :=
  ⟨some x.pc,fun j => StagingBank.tape (frame d (inner d j)) j (x.tape j)⟩

noncomputable def setOrigin (deep : Bool) (a : Cell d) : Cell d := ((a.1.1,deep),a.2)

variable [DecidableEq (Letter d)]

noncomputable def rule (delimiter : Letter d) : Rule (Cell d) (Option Uniform.FenceInit.Control) (W d I)
  | none, h => some (some (.scan true),fun j => (setOrigin d (inner d j) (h j),.stay))
  | some q, h => (Uniform.FenceInit.rule delimiter none q (fun j => (track d (inner d j)).read (h j))).map
    fun (q',acts) => (some q',fun j => ((track d (inner d j)).write (h j) (acts j).1,(acts j).2))

/-- Logical words independently loaded on the covered work tapes. -/
noncomputable def words (s : List Ltr) (i : J d I) : List (Letter d) :=
  match i with
  | some (.inl j) => if j = ChunkDispatch.output (StagingOpen.cmd d) then (s.map Sum.inl).map some else []
  | _ => []

noncomputable def before (width : List (Letter d)) (ws : J d I → List (Letter d)) :
    Config (Cell d) (Option Uniform.FenceInit.Control) (W d I) :=
  ⟨none,fun i => Tape.loaded (plain d none) ((match i with | none => width | some j => ws j).map (plain d))⟩

end StagingMarks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open StagingSerialize (content put read raw)

noncomputable def token (d : Driver) : StagingControl.Letter d := some (.inl (.bit false))
noncomputable def delimiter (d : Driver) : StagingControl.Letter d := some (.inl .sep)
noncomputable def first (d : Driver) (C n : ℕ) := List.replicate (StagingProtection.Rpub C n) (token d)

noncomputable def rule (d : Driver) (C : ℕ) : Rule (StagingProtection.Cell d) (Phase C) Bool := fun q h =>
  let keep (q' : Phase C) (s o : Move) := some (q',pair (h false,s) (h true,o))
  match q with
  | .emit j => some (emitAt C (j.val+1),pair (h false,.stay) (put d (.bit false),.right))
  | .scan => match read d (h false) with
    | some (.bit _) => keep (start C) .right .stay
    | _ => some (.back,pair (h false,.stay) (put d .sep,.stay))
  | .back => if (read d (h true)).isSome then keep .back .stay .left else keep .done .stay .right
  | .done => none

noncomputable def initial (d : Driver) (C : ℕ) (x y : Word) : Config (StagingProtection.Cell d) (Phase C) Bool :=
  ⟨start C, StagingSerialize.tapes d x y []⟩

noncomputable def widthTape (d : Driver) (C n : ℕ) :=
  Tape.loaded (StagingMarks.plain d none) ((first d C n ++ [delimiter d]).map (StagingMarks.plain d))

noncomputable def doneConfig (d : Driver) (C : ℕ) (x y : Word) : Config (StagingProtection.Cell d) (Phase C) Bool :=
  ⟨.done,pair (Reset.atHead x.length (content d (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y))) (widthTape d C x.length)⟩

noncomputable def zeros (n : ℕ) : List Ltr := List.replicate n (.bit false)

end StagingWidth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq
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
open StagingProtection (Cell Tapes)

variable {I P Q A X Y : Type} (d : Driver)

noncomputable abbrev Axis (d : Driver) (I : Type) := Index (Tapes d I)

noncomputable def inputReg : Tapes d I := some (some (StagingOuterOutput.source d))

noncomputable def markIndex : StagingMarks.W d I → Axis d I
  | none => .inl true
  | some j => .inr (some j)

noncomputable def markRoute : Route (StagingMarks.W d I) (Axis d I) where
  index := ⟨markIndex d, by rintro (_|a) (_|b) h <;> simp_all [markIndex]⟩
  localIndex
    | .inl true => some none
    | .inr (some i) => some (some i)
    | _ => none
  exactIndex := by
    intro i j
    change _ ↔ markIndex d i = j
    rcases i with _|i <;> rcases j with (_|_)|(_|j) <;> simp [markIndex,eq_comm]

noncomputable def mapper (r : Route X Y) (rest : Y → Tape A) (x : Config A Q X) : Config A Q Y :=
  ⟨x.pc,r.put x.tape rest⟩

noncomputable def rejected (k : ℕ) : StagingSerialize.Phase k → Bool
  | .rejected => true
  | _ => false

noncomputable def serial (k : ℕ) := StagingReject.rule (rejected k) (StagingSerialize.rule d k)

variable [DecidableEq I] [DecidableEq (StagingControl.Letter d)]

noncomputable abbrev PC (k : ℕ) (P : Type) := (StagingSerialize.Phase k ⊕ P) ⊕ Option Uniform.FenceInit.Control

noncomputable def prelude_ (k : ℕ) (wd : Rule (Cell d) P Bool) (wstart : P) (sep : StagingControl.Letter d) :
    Rule (Cell d) (PC k P) (Axis d I) :=
  TapeSequence.rule (TapeSequence.rule ((inputRoute (inputReg d)).rule (serial d k))
      ((publicRoute _).rule wd) wstart)
    ((markRoute d).rule (StagingMarks.rule d sep)) none

noncomputable def start (k : ℕ) : PC k P := .inl (.inl (StagingSerialize.start k))
noncomputable def done (k : ℕ) : PC k P := .inr (some .done)

noncomputable def initial (k : ℕ) (x y : Word) : Config (Cell d) (PC k P) (Axis d I) :=
  initialConfig (start k) (.inl false) (StagingProtection.bit d) (StagingSerialize.put d .sep)
    (StagingProtection.blank d) x y

noncomputable def prepared (k C n : ℕ) (s : List Ltr) (raw width : Tape (Cell d)) :
    Config (Cell d) (PC k P) (Axis d I) :=
  ⟨done k,store raw width (StagingProtection.initial (D:=Unit) d C n s).tape⟩

noncomputable def blankTape := Tape.loaded (StagingProtection.blank d) []

noncomputable def rawTape (x y : Word) :=
  Tape.loaded (StagingProtection.blank d) ((StagingSerialize.raw x y).map (StagingSerialize.put d))

noncomputable def particles (s : List Ltr) : Tapes d I → Tape (Cell d) :=
  fun j => if j = inputReg d then Tape.loaded (StagingProtection.blank d) (s.map (StagingSerialize.put d))
    else blankTape d

/-- The early split check loops on rejection; all later halting preparation
states hand off to the supplied guarded candidate. -/
noncomputable def machine (k C : ℕ) (post : Rule (Cell d) Q (Tapes d I)) (q : Q) :=
  TapeSequence.rule (prelude_ d k (StagingWidth.rule d C) (StagingWidth.start C) (StagingWidth.delimiter d))
    ((coreRoute _).rule post) q

noncomputable def initialMachine (k C : ℕ) (x y : Word) : Config (Cell d)
    (PC k (StagingWidth.Phase C) ⊕ Q) (Axis d I) :=
  TapeSequence.relabel Sum.inl (initial d k x y)

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedPrelude
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numerical rows of the routed public startup -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl
noncomputable section

variable {I P : Type} [Fintype I] [DecidableEq I] [Finite P] (d : Driver)
    [DecidableEq (StagingControl.Letter d)]

noncomputable abbrev preNum (P : Type) [Finite P] (k : ℕ) : CNumbering (StagingStartup.PC k P) :=
  ((SerializeRows.states k).sum (num P)).sum (num (Option Uniform.FenceInit.Control))

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def codeLetter : Ltr → ℕ
  | .node => 0
  | .bit false => 1
  | .bit true => 2
  | .sep => 3

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed instruction cases and counter destinations of the staged serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open CommonAlphabet IntegerMultiplication TM Code StagingSerialize
open ChunkControl (Driver)
open StagingProtection (Cell)

noncomputable def headerMode : Ltr → Fin 14
  | .node => 10
  | .bit false => 11
  | .bit true => 12
  | .sep => 13

noncomputable def phaseMode {k : ℕ} : Phase k → Fin 14
  | .turn => 0
  | .back => 1
  | .scan => 2
  | .payload false => 3
  | .payload true => 4
  | .returnIn => 5
  | .returnOut => 6
  | .ready => 7
  | .rejected => 8
  | .check _ => 9
  | .header j => headerMode (header k)[j]

/-- Enumerate the finitely many letter and head updates. The halt field is 12.
Only the destination field requires further interpretation depending on k. -/
noncomputable def instruction (d : Driver) (a : CommonAlphabet.CNumbering (Cell d)) (m : Fin 14)
    (h : Bool → Cell d) : ℕ × ℕ :=
  let moves := CNumbering.bool.arrow (a.prod CNumbering.move)
  let keep (t : ℕ) (s o : Move) := (t,(moves.equiv (Expand.pair (h false,s) (h true,o))).val)
  let emit (t : ℕ) (s o : Move) (v : Ltr) := (t,(moves.equiv (Expand.pair (h false,s) (put d v,o))).val)
  match m with
  | 0 => keep 1 .left .stay
  | 1 => if (read d (h false)).isSome then keep 1 .left .stay else keep 10 .right .stay
  | 2 => match read d (h false) with
    | some (.bit b) => emit (if b then 4 else 3) .right .right .node
    | some .sep => emit 2 .right .right (.bit false)
    | some .node => keep 8 .stay .stay
    | none => emit 5 .left .stay (.bit false)
  | 3 => emit 2 .stay .right (.bit false)
  | 4 => emit 2 .stay .right (.bit true)
  | 5 => if (read d (h false)).isSome then keep 5 .left .stay else keep 6 .right .stay
  | 6 => if (read d (h true)).isSome then keep 6 .stay .left else keep 7 .stay .right
  | 7 | 8 => (12,0)
  | 9 => match read d (h false) with
    | some (.bit _) => keep 9 .right .stay
    | _ => keep 8 .stay .stay
  | 10 => emit 11 .stay .right .node
  | 11 => emit 11 .stay .right (.bit false)
  | 12 => emit 11 .stay .right (.bit true)
  | 13 => emit 11 .stay .right .sep

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable physical transition rows for the staged operand serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open CommonAlphabet IntegerMultiplication StagingSerialize
open ChunkControl (Driver)
open StagingProtection (Cell)

variable (d : Driver) (a : CommonAlphabet.CNumbering (Cell d))

noncomputable def field (get : ℕ × ℕ → ℕ) :=
  Routing.lookup₂ (CNumbering.fin 14) (CNumbering.bool.arrow a)
    (fun m h => get (instruction d a m h))

noncomputable def eval (k : ℕ) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let m := mode k p.1
  resolve k p.1 (field d a Prod.fst m p.2, field d a Prod.snd m p.2)

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedPositive
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows of the complete positive branch with the paper's index convention -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type} (d : Driver)
    [DecidableEq (StagingControl.Letter d)] (C : ℕ)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

noncomputable abbrev positiveStates (l : ℕ) :=
  (preNum (StagingWidth.Phase C) (IndexedRules.split l)).sum
    (states (I:=I) d q (IndexedRules.template l))

noncomputable def positive (l : ℕ) := StagingStartup.machine d (IndexedRules.split l) C
  (StagingReject.successful d (g (IndexedRules.template l)) (e (IndexedRules.template l)))
  (entry (I:=I) d (Q (IndexedRules.template l)))

noncomputable def positiveStart (l : ℕ) : StagingStartup.PC (IndexedRules.split l) (StagingWidth.Phase C) ⊕
    StagingProtection.State d (StagingDigit.PC (Q (IndexedRules.template l)) I) :=
  .inl (StagingStartup.start (IndexedRules.split l))

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallbackLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single finite bank for generated staged attempts and the schoolbook fallback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallback

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)

noncomputable abbrev school := ChunkFallback.schoolbook
noncomputable abbrev Private := Option school.I
noncomputable abbrev Local (d : Driver) (I : Type) := Pipeline.Index (StagingProtection.Tapes d I)
noncomputable abbrev Axes (d : Driver) (I : Type) := Local d I ⊕ Private

noncomputable instance instFiniteISchool : Finite school.I := school.finiteI
noncomputable instance instFiniteASchool : Finite school.A := school.finiteA
noncomputable instance instFiniteQSchool : Finite school.Q := school.finiteQ

noncomputable def inp (d : Driver) (I : Type) : Axes d I := .inl (.inl false)
noncomputable def out (d : Driver) (I : Type) : Axes d I := .inl (.inr none)

noncomputable def positiveRoute (d : Driver) (I : Type) : Route (Local d I) (Axes d I) where
  index := Function.Embedding.inl
  localIndex
    | .inl i => some i
    | .inr _ => none
  exactIndex := by intro i j; cases j <;> simp [eq_comm]

noncomputable def schoolPort (d : Driver) (I : Type) : Index Private → Axes d I
  | .inl false => inp d I
  | .inl true => out d I
  | .inr i => .inr i

noncomputable def schoolRoute (d : Driver) (I : Type) : Route (Index Private) (Axes d I) where
  index := ⟨schoolPort d I, by
    rintro ((_|_)|i) ((_|_)|j) h <;> simp_all [schoolPort,inp,out]⟩
  localIndex
    | .inl (.inl false) => some (.inl false)
    | .inl (.inr none) => some (.inl true)
    | .inr i => some (.inr i)
    | _ => none
  exactIndex := by
    intro i j
    change _ ↔ schoolPort d I i = j
    rcases i with ((_|_)|i) <;> rcases j with (((_|_)|(_|j))|s) <;> simp [schoolPort,inp,out,eq_comm]

noncomputable def embed (d : Driver) : Public.Letter → StagingProtection.Cell d
  | none => StagingProtection.blank d
  | some none => StagingSerialize.put d .sep
  | some (some b) => StagingProtection.bit d b

noncomputable def read (d : Driver) (a : StagingProtection.Cell d) : Public.Letter :=
  match StagingSerialize.read d a with
  | some .sep => Public.sep
  | some (.bit b) => Public.bit b
  | _ => none

@[simp] theorem read_embed (d : Driver) (s : Public.Letter) : read d (embed d s) = s := by
  rcases s with _|(_|b) <;> rfl

end StagingFallback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedPrograms
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The indexed candidate source consumed by the physical race -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl GeneratorInputRun
noncomputable section

variable {I F : Type} [Fintype I] [DecidableEq I] [Finite F] {Q : ℕ → Type}
    (d : Driver) [DecidableEq (StagingControl.Letter d)] (C : ℕ)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)
    (fallback : Rule (StagingProtection.Cell d) F (StagingFallback.Axes d I)) (f : F)

noncomputable abbrev fullStates (l : ℕ) := IndexedRules.states (num F) (positiveStates (I:=I) d C q) l

noncomputable def fullFast (l : ℕ) := (StagingFallback.positiveRoute d I).rule (positive d C g e l)

/-- The zero program and every successor have separate finite controls, but their
transitions use a single fixed alphabet, physical tape bank and read order. -/
noncomputable def withFallback : Programs (StagingProtection.Cell d) (StagingFallback.Axes d I) where
  Q := IndexedRules.State F (fun l => StagingStartup.PC (IndexedRules.split l) (StagingWidth.Phase C) ⊕
    StagingProtection.State d (StagingDigit.PC (Q (IndexedRules.template l)) I))
  count l := (fullStates (I:=I) (F:=F) d C q l).size
  stateNumber l := (fullStates (I:=I) (F:=F) d C q l).equiv
  entry := IndexedRules.entry f (positiveStart (I:=I) (Q:=Q) d C)
  machine := IndexedRules.rule fallback (fullFast d C g e)
  reads := ((num (StagingFallback.Axes d I)).arrow (num (StagingProtection.Cell d))).all
  complete := ((num (StagingFallback.Axes d I)).arrow (num (StagingProtection.Cell d))).mem_all

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallback
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The schoolbook fallback on exactly the shared public ports and alphabet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallback

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkTask ChunkLoop ScheduleMachine

noncomputable section
open scoped Classical

local instance instFintypeASchool : Fintype school.A := Fintype.ofFinite _
local instance instFintypeISchool : Fintype school.I := Fintype.ofFinite _
local instance instDecidableEqISchool : DecidableEq school.I := Classical.decEq _

noncomputable def code := oneHot (Fintype.equivFin school.A) school.blank

noncomputable def decodeSchool (a : school.A) : Option Bool :=
  if a = school.bit true then some true else if a = school.bit false then some false else none

noncomputable abbrev PC := SourceControl school.A school.Q school.I code.width

noncomputable def start : PC := sourceEntry school.A school.Q school.I code.width

noncomputable def publicMachine : Rule Public.Letter PC (Pipeline.Index Private) :=
  sourceMachine code school.bit school.sep decodeSchool school.inp school.out school.machine school.beginState

noncomputable def track (d : Driver) : StagingBank.Track Public.Letter (StagingProtection.Cell d) :=
  ⟨read d,fun _ a => embed d a⟩

noncomputable def frame (d : Driver) : StagingBank.Frame (track d) (Pipeline.Index Private) :=
  ⟨fun _ => 0,fun _ _ => embed d,fun _ _ => read_embed d,fun _ _ _ _ => rfl⟩

noncomputable def machine (d : Driver) (I : Type) : Rule (StagingProtection.Cell d) PC (Axes d I) :=
  StagingBank.rule (schoolRoute d I) (track d) publicMachine

noncomputable def ports (d : Driver) (I : Type) : GeneratorInputRun.Ports (StagingProtection.Cell d) (Axes d I) where
  inp := inp d I
  out := out d I
  blank := StagingProtection.blank d
  sep := StagingSerialize.put d .sep
  bit := StagingProtection.bit d
  decode a := (read d a).join
  distinct := by intro h; cases h
  letters := by
    refine ⟨?_,?_,?_⟩
    · intro a b h
      exact Option.some.inj (Option.some.inj (congrArg (read d) h))
    · intro b
      constructor <;> intro h <;> cases h
    · intro h
      cases h
  decoding := ⟨rfl,fun _ => rfl⟩

noncomputable def time := 32*(code.width+1)*(school.time+3)+1
noncomputable def space := (48*(code.width+1)+3*Fintype.card (Pipeline.Index Private))*(school.space+2)

noncomputable def parked (d : Driver) (I : Type) (x : Config Public.Letter PC (Pipeline.Index Private)) :=
  StagingBank.parked (schoolRoute d I) (frame d) (fun _ => Tape.loaded (StagingProtection.blank d) []) x

end
end StagingFallback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Oversize split exponents on the complete physical startup machine

An oversized threshold is detected on the separator. Rejection becomes a
stationary self-loop before width generation or any candidate computation.
Thus every time cutoff sees the same linear strip, with no halting endpoint.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open StagingProtection (Cell Tapes)

variable {I Q : Type} [DecidableEq I] (d : Driver) [DecidableEq (StagingControl.Letter d)]

noncomputable def serialConfig (k C : ℕ) (x : Config (Cell d) (StagingSerialize.Phase k) Bool) :
    Config (Cell d) (PC k (StagingWidth.Phase C) ⊕ Q) (Axis d I) :=
  TapeSequence.relabel Sum.inl (TapeSequence.relabel Sum.inl (TapeSequence.relabel Sum.inl
    (mapper (inputRoute (inputReg d)) (fun _ => blankTape d) x)))

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a literal pair to the call-ready physical workspace

The initialization executes the split check, copies the serialized request,
generates the radius, installs both marker layers, and hands off at the
prescribed control state. Every intermediate state counts towards its clock.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open StagingProtection (Cell Tapes)

variable {I P Q A X Y : Type} (d : Driver)

variable [DecidableEq I] [DecidableEq (StagingControl.Letter d)]

noncomputable abbrev prepRule (k C : ℕ) : Rule (Cell d) (PC k (StagingWidth.Phase C)) (Axis d I) :=
  prelude_ d k (StagingWidth.rule d C) (StagingWidth.start C) (StagingWidth.delimiter d)

noncomputable def sourceAt (x y : Word) : Tape (Cell d) :=
  Reset.atHead x.length (StagingSerialize.content d (StagingSerialize.raw x y))

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution from unmarked public input

A completed initialization can be followed by an arbitrary staged machine.
Actual halting traces reflect to the post-initialization machine. Their public
output is the same complete tape at the routed output address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open StagingProtection (Cell Tapes)

variable {I P Q A : Type} (d : Driver)

noncomputable def expose (src wd : Tape A) (x : Config A Q I) : Config A (P ⊕ Q) (Index I) :=
  ⟨.inr x.pc,store src wd x.tape⟩

variable [DecidableEq I] [DecidableEq (StagingControl.Letter d)]

noncomputable def staged (q : Q) (C n : ℕ) (s : List Ltr) : Config (Cell d) Q (Tapes d I) :=
  ⟨q,(StagingProtection.initial (D:=Unit) d C n s).tape⟩

noncomputable abbrev active (C : ℕ) (p : ChunkTask.Input) (v : Config (Cell d) Q (Tapes d I)) :
    Config (Cell d) (PC p.k (StagingWidth.Phase C) ⊕ Q) (Axis d I) :=
  expose (sourceAt d p.x p.y) (StagingWidth.widthTape d C p.n) v

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupCandidate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw-input candidate family for the uniform schedule

The split exponent belongs to finite control. Every attempt begins with two
bare binary strings and a separator on the public input. A halt returns the
whole padded product on a separate public output tape. The common space
bound also covers an aborted guard and an inadmissible split.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartupCandidate

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline Filter
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases
open StagingProtection (Cell Tapes)

variable {I Q : Type} [Fintype I] [DecidableEq I] (d : Driver)

noncomputable abbrev PostState (d : Driver) (Q I : Type) := StagingProtection.State d (StagingDigit.PC Q I)
noncomputable abbrev State (d : Driver) (k C : ℕ) (Q I : Type) := StagingStartup.PC k (StagingWidth.Phase C) ⊕ PostState d Q I

noncomputable def entry : PostState d Q I :=
  (false,some (.inl (.inl (ChunkDispatch.start (StagingOpen.cmd d) .load))))

noncomputable def start (k C : ℕ) : State d k C Q I := .inl (StagingStartup.start k)

noncomputable def initial (k C : ℕ) (x y : Word) :
    Config (Cell d) (State d k C Q I) (StagingStartup.Axis d I) :=
  initialConfig (start d k C) (.inl false) (StagingProtection.bit d) (StagingSerialize.put d .sep)
    (StagingProtection.blank d) x y

variable [DecidableEq (StagingControl.Letter d)]

noncomputable def rule (k C : ℕ) (g : Rule Public.Letter Q (Index I)) (q : Q) :
    Rule (Cell d) (State d k C Q I) (StagingStartup.Axis d I) :=
  StagingStartup.machine d k C (StagingReject.successful d g q) (entry d)

end StagingStartupCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedFinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal programs for the fallback and every positive pair of parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl GeneratorInputRun
noncomputable section

noncomputable def fallbackNum : CNumbering StagingFallback.PC :=
  let a := num StagingFallback.school.A
  let w := StagingFallback.code.width
  CNumbering.pipeline a (CNumbering.controller a (num StagingFallback.school.Q) (num StagingFallback.school.I) w).align w

local instance instFinitePC : Finite StagingFallback.PC :=
  Finite.of_injective fallbackNum.equiv fallbackNum.equiv.injective

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) (C : ℕ)
local instance instDecidableEqLetter : DecidableEq (StagingControl.Letter d) := Classical.decEq _
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

noncomputable def programs : Programs (StagingProtection.Cell d) (StagingFallback.Axes d I) :=
  withFallback d C q g e (StagingFallback.machine d I) StagingFallback.start

@[simp] theorem programs_zero :
    (programs d C q g e).machine 0 = StagingFallback.machine d I := rfl

@[simp] theorem programs_succ (l : ℕ) :
    (programs d C q g e).machine (l+1) = (StagingFallback.positiveRoute d I).rule
      (StagingStartupCandidate.rule d (IndexedRules.split l) C (g (IndexedRules.template l))
        (e (IndexedRules.template l))) := rfl

@[simp] theorem entry_zero : (programs d C q g e).entry 0 = StagingFallback.start := rfl

@[simp] theorem entry_succ (l : ℕ) :
    (programs d C q g e).entry (l+1) = StagingStartupCandidate.start (I:=I) (Q:=Q (IndexedRules.template l))
      d (IndexedRules.split l) C := rfl

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallbackRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact physical routing of a positive candidate into the shared fallback bank

The candidate uses the standard literal input and output ports. All added
tapes start blank, stay parked, and contribute no head excursion. A halting
shared trace reflects to the corresponding halting local trace at exactly
the same step count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallbackRoute

open IntegerMultiplication TM CommonAlphabet.Pipeline
open ChunkControl (Driver)

variable {A Q I J : Type} (r : Route I J)

noncomputable def routed (blank : A) (x : Config A Q I) : Config A Q J :=
  ⟨x.pc,r.put x.tape (fun _ => Tape.loaded blank [])⟩

end StagingFallbackRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingComparisonPositive
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Positive generated comparisons on the common physical bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingComparisonPositive

open IntegerMultiplication TM Code Bits CommonAlphabet Filter Generator
open Generator.Staged (positive positiveStart fullFast)
open StagingFallback (Axes inp out)
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) [DecidableEq (StagingControl.Letter d)] (C : ℕ)
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

local notation "B" => StagingProtection.blank d
local notation "b" => StagingProtection.bit d
local notation "sep" => StagingSerialize.put d Ltr.sep

/-- The positive finite control starts with exactly the two bare operands. -/
noncomputable def initial (l : ℕ) (x y : Word) :=
  initialConfig (positiveStart (I:=I) (Q:=Q) d C l) (inp d I) b sep B x y

/-- A fixed coefficient pays for every positive candidate and every cutoff,
including visits to the parked schoolbook tapes. -/
noncomputable def D (d : Driver) (I : Type) (C : ℕ) :=
  Nat.card (Axes d I) * (2*(24*(C+50)+77)+3)

noncomputable def LocalFinishes {P : Type} (m : Rule Public.Letter P (Pipeline.Index I)) (s : P)
    (k n : ℕ) (x y : Word) (E H : ℝ) : Prop :=
  ∃ t z w, ((t+1:ℕ):ℝ) ≤ H*n*logScale n^E ∧
    Trace (advance (StagingStartupCandidate.rule d k C m s))
      (StagingStartupCandidate.initial d k C x y) t z ∧
    advance (StagingStartupCandidate.rule d k C m s) z = none ∧
    whole B (w.map b) (z.tape (.inr none)) ∧ w.length = 2*n ∧ bitValue w = bitValue x * bitValue y

/-- The selected run retains its clock, its full literal output, a uniform
bound on every head, and a uniform count of all visited physical cells. -/
noncomputable def Finishes (l n : ℕ) (x y : Word) (E H : ℝ) : Prop :=
  ∃ t z w, ((t+1:ℕ):ℝ) ≤ H*n*logScale n^E ∧
    FencedRun (fullFast d C g e l) (fun _ => -((StagingStartup.budget C n+1 : ℕ):ℤ))
      (fun _ => StagingStartup.budget C n+1)
      (initial (Q:=Q) d C l x y) t z ∧ advance (fullFast d C g e l) z = none ∧
    whole B (w.map b) (z.tape (out d I)) ∧ w.length = 2*n ∧ bitValue w = bitValue x * bitValue y ∧
    VisitsAtMost (fullFast d C g e l) (initial (Q:=Q) d C l x y) t (D d I C*(n+1))

end StagingComparisonPositive

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallbackComparison
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal common-alphabet schoolbook comparison at index zero -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallback

open IntegerMultiplication TM ScheduleMachine GeneratorInputRun Uniform.IndexedSlot
open ChunkControl (Driver)
open scoped Classical

variable (d : Driver) (I : Type) [Finite I]

noncomputable def cells := Nat.card (Axes d I)*(2*space+1)

noncomputable abbrev input (n : ℕ) (x : ScheduleMachine.Input n) :=
  initialConfig start (ports d I).inp (ports d I).bit (ports d I).sep (ports d I).blank (xbits x) (ybits x)

end StagingFallback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingComparisons
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparison certificates for the very same indexed programs whose ROMs are emitted -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged

open IntegerMultiplication TM CommonAlphabet Filter ScheduleMachine GeneratorInputRun
open ChunkControl (Driver)
open scoped Classical

noncomputable def coverage (d : Driver) (I : Type) (C : ℕ) :=
  max (StagingFallback.cells d I) (StagingComparisonPositive.D d I C)

end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the chronological sequence of batched half-stage descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Staff Strip Carry SynchronizedPermutationBudget

noncomputable def regime : Regime Tally := ⟨Code.size,send,Dom.base _⟩

/-- A Fourier interpreter ticket contains the width, direction and stage index
in the order used by the public dispatcher. -/
noncomputable def ticketQuery (t : FixedLayerTickets.Ticket) : Query := (t.2.2.1,t.2.1,t.2.2.2)

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end


