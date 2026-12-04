-- Prove2me | Definitions.hex_93.hex_06.Def_OAIQ684N010
-- name    : OAIQ684N010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:25:52.402665+00:00
-- url     : https://prove2.me/theorems/93065ef8-732e-5136-a19f-834144f0a1f0
-- title:
--   Definitions bundle OAIQ684N010 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 688 declarations of OpenAI's Lean: 567 definitions, 19 inductive types or structures, 5 instances and 97 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.BoxFin.highBit`, `OAI.Computability.NearSquareRoot.BoxFin.offFields`, `OAI.Computability.NearSquareRoot.ChirpTable.OuterChirp.numerator`, `OAI.Computability.NearSquareRoot.ChunkTask.Descriptor`, `OAI.Computability.NearSquareRoot.CommonAlphabet.Compact.address`, `OAI.Computability.NearSquareRoot.CommonAlphabet.Compact.buf`, `OAI.Computability.NearSquareRoot.CommonAlphabet.bufferAt`, `OAI.Computability.NearSquareRoot.EffectiveMix.Fixed`, `OAI.Computability.NearSquareRoot.EffectiveSelect.chooseCmd`, `OAI.Computability.NearSquareRoot.EffectiveSelect.split`, `OAI.Computability.NearSquareRoot.EffectiveSelect.splitFile`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.reserves`, `OAI.Computability.NearSquareRoot.FixedLayer.classify`, `OAI.Computability.NearSquareRoot.FixedLayer.volumeTerm`, `OAI.Computability.NearSquareRoot.Generator.ExpandRows.body`, `OAI.Computability.NearSquareRoot.Generator.Input.dst`, `OAI.Computability.NearSquareRoot.Generator.Input.endDst`, `OAI.Computability.NearSquareRoot.Generator.Input.src`, `OAI.Computability.NearSquareRoot.Generator.branchTable`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Control`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.Control`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.alphabetRule`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.mapConfig`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.mapTape`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.parseTime`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.source`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.sourceTape`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.symbolWord`, `OAI.Computability.NearSquareRoot.GeneratorPipeline.token`, `OAI.Computability.NearSquareRoot.GeneratorROM.config`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.actionDigit`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.changeAt`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.decodePC`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.decodeTop`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitIndexNum`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.heads`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.inputTape`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.inputWords`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.loaded`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.output` and 546 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `NearSquareRoot_BoundedProductRight`, `NearSquareRoot_CommonAlphabetIO`, `NearSquareRoot_CommonAlphabetIOCompact`, `NearSquareRoot_CommonAlphabetROMCellsTrace`, `NearSquareRoot_CommonAlphabetRead`, `NearSquareRoot_FixedCandidatePermutationMeasurements`, `NearSquareRoot_FixedLayerClock`, `NearSquareRoot_FixedLayerDispatch`, `NearSquareRoot_InterchangeAddress`, `NearSquareRoot_InterchangeFrame`, `NearSquareRoot_InterchangeOpcodeCodec`, `NearSquareRoot_InterchangePayloadBank`, `NearSquareRoot_InterchangePayloadTemplate`, `NearSquareRoot_InterchangeROMAddress`, `NearSquareRoot_InterchangeROMAddressAffineWidth`, `NearSquareRoot_InterchangeROMAddressAffineWidthClock`, `NearSquareRoot_InterchangeROMAddressCommand`, `NearSquareRoot_InterchangeROMAddressEffective`, `NearSquareRoot_InterchangeROMAddressMajorant`, `NearSquareRoot_InterchangeROMAddressMirror`, `NearSquareRoot_InterchangeROMAddressMirrorNative`, `NearSquareRoot_InterchangeROMAddressWordBound`, `NearSquareRoot_InterchangeROMBankCarve`, `NearSquareRoot_InterchangeROMBankCompose`, `NearSquareRoot_InterchangeROMBankReindex`, `NearSquareRoot_InterchangeROMColorBatch`, `NearSquareRoot_InterchangeROMColors`, `NearSquareRoot_InterchangeROMEffectiveCell`, `NearSquareRoot_InterchangeROMLeafMasksBank`, `NearSquareRoot_InterchangeROMLeafMasksShape`, `NearSquareRoot_InterchangeROMLeafMasksSingle`, `NearSquareRoot_InterchangeROMOuterRulers`, `NearSquareRoot_InterchangeROMOuterRulersTemplate`, `NearSquareRoot_InterchangeROMRepairApply`, `NearSquareRoot_InterchangeROMRepairPhysical`, `NearSquareRoot_InterchangeROMRepairPhysicalBounded`, `NearSquareRoot_InterchangeROMRepairPhysicalBudget`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrection`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionBroadcast`, `NearSquareRoot_InterchangeROMRepairPhysicalLocal`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalLift`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalRealize`, `NearSquareRoot_InterchangeROMRepairPhysicalScript`, `NearSquareRoot_InterchangeROMRepairPhysicalSelected`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease`, `NearSquareRoot_InterchangeROMRepairPhysicalSweep`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBank`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBroadcast`, `NearSquareRoot_InterchangeROMRepairPhysicalTables`, `NearSquareRoot_InterchangeROMRoute`, `NearSquareRoot_InterchangeROMStageComputeLeg`, `NearSquareRoot_InterchangeROMStageExecute`, `NearSquareRoot_InterchangeROMStageRoles`, `NearSquareRoot_InterchangeROMStageRows`, `NearSquareRoot_InterchangeROMStageSelect`, `NearSquareRoot_InterchangeROMStageTableCorrect`, `NearSquareRoot_InterchangeROMStageTableCoverage`, `NearSquareRoot_InterchangeROMStageTableMatrix`, `NearSquareRoot_InterchangeROMStageVerify`, `NearSquareRoot_InterchangeROMStageVerifyImage`, `NearSquareRoot_InterchangeROMStageVerifyIndex`, `NearSquareRoot_InterchangeROMStageVerifyPayload`, `NearSquareRoot_InterchangeROMStageVerifyTemplate`, `NearSquareRoot_InterchangeROMStageVolumeBounds`, `NearSquareRoot_InterchangeROMStageVolumeCoefficient`, `NearSquareRoot_InterchangeROMStars`, `NearSquareRoot_InterchangeROMTable`, `NearSquareRoot_InterchangeROMTableCorrection`, `NearSquareRoot_InterchangeROMTableDecode`, `NearSquareRoot_InterchangeROMTableSeries`, `NearSquareRoot_InterchangeRectangle`, `NearSquareRoot_InterchangeRepairProgram`, `NearSquareRoot_InterchangeRequestHeader`, `NearSquareRoot_InterchangeSignRuns`, `NearSquareRoot_InterchangeSpectralFibre`, `NearSquareRoot_InterchangeSpectralHeaders`, `NearSquareRoot_InterchangeSpectralMask`, `NearSquareRoot_InterchangeSpectralRequest`, `NearSquareRoot_InterchangeSpectralRuns`, `NearSquareRoot_InterchangeSpectralStep`, `NearSquareRoot_InterchangeSpectralTile`, `NearSquareRoot_InterchangeStageRoute`, `NearSquareRoot_KernelEffectiveFamily`, `NearSquareRoot_KernelEffectiveFamilyFold`, `NearSquareRoot_KernelEffectiveFamilyIterate`, `NearSquareRoot_KernelEffectiveMix`, `NearSquareRoot_KernelEffectiveMixBankLayout`, `NearSquareRoot_KernelEffectiveMixBankPacket`, `NearSquareRoot_KernelEffectiveTranspose`, `NearSquareRoot_KernelPassMixBankLayout`, `NearSquareRoot_KernelPassMixBanks`, `NearSquareRoot_KernelPassMixPhysical`, `NearSquareRoot_KernelScaleNorm`, `NearSquareRoot_PhysicalWalshBaseField`, `NearSquareRoot_PhysicalWalshChecked`, `NearSquareRoot_PhysicalWalshChildLanes`, `NearSquareRoot_PhysicalWalshCompile`, `NearSquareRoot_PhysicalWalshCompileBank`, `NearSquareRoot_PhysicalWalshCompileChildAdapterSpec`, `NearSquareRoot_PhysicalWalshCompileChildHeader`, `NearSquareRoot_PhysicalWalshCompileChildRun`, `NearSquareRoot_PhysicalWalshCompileEffective`, `NearSquareRoot_PhysicalWalshCompileFrameCode`, `NearSquareRoot_PhysicalWalshCompileFrames`, `NearSquareRoot_PhysicalWalshCompileLane`, `NearSquareRoot_PhysicalWalshCompileScan`, `NearSquareRoot_PhysicalWalshCompileSwapRulers`, `NearSquareRoot_PhysicalWalshCompileSwapStage`, `NearSquareRoot_PhysicalWalshCompileXorRoute`, `NearSquareRoot_PhysicalWalshElementaryGate`, `NearSquareRoot_PhysicalWalshElementarySchedule`, `NearSquareRoot_PhysicalWalshGrid`, `NearSquareRoot_PhysicalWalshGridMixNorm`, `NearSquareRoot_PhysicalWalshLaneIndex`, `NearSquareRoot_PhysicalWalshNodeBase`, `NearSquareRoot_PhysicalWalshNodeBaseNorm`, `NearSquareRoot_PhysicalWalshNodeHeader`, `NearSquareRoot_PhysicalWalshNodeSwap`, `NearSquareRoot_PhysicalWalshNodeXorBits`, `NearSquareRoot_PhysicalWalshPieceBudget`, `NearSquareRoot_PhysicalWalshPlan`, `NearSquareRoot_PhysicalWalshRecursion`, `NearSquareRoot_PhysicalWalshRelease`, `NearSquareRoot_PhysicalWalshSwapCodec`, `NearSquareRoot_PhysicalWalshSwapData`, `NearSquareRoot_PhysicalWalshXorFrames`, `NearSquareRoot_PhysicalWalshXorThreshold`, `NearSquareRoot_PrecisionGridAddressLookup`, `NearSquareRoot_PrecisionGridInstruction`, `NearSquareRoot_PrecisionOuterChirp`, `NearSquareRoot_PrecisionPhaseStream`, `NearSquareRoot_PrecisionPlan`, `NearSquareRoot_PrecisionPlanNode`, `NearSquareRoot_PrecisionProductHeader`, `NearSquareRoot_PrecisionRecordAdjoint`, `NearSquareRoot_PrecisionScaledChirp`, `NearSquareRoot_PrecisionSlotTable`, `NearSquareRoot_ScheduleChunkSetup`, `NearSquareRoot_ScheduleChunkWidth`, `NearSquareRoot_ScheduleGeneratorExpandRows`, `NearSquareRoot_ScheduleGeneratorInput`, `NearSquareRoot_ScheduleGeneratorInputRun`, `NearSquareRoot_ScheduleGeneratorNumberedTable`, `NearSquareRoot_ScheduleGeneratorROM`, `NearSquareRoot_ScheduleGeneratorROMPipeline`, `NearSquareRoot_ScheduleGeneratorSyntaxDigit`, `NearSquareRoot_ScheduleGeneratorSyntaxNumbering`, `NearSquareRoot_ScheduleGeneratorSyntaxPack`, `NearSquareRoot_ScheduleGeneratorSyntaxPackInput`, `NearSquareRoot_ScheduleGeneratorSyntaxPackOutput`, `NearSquareRoot_ScheduleGeneratorSyntaxPadding`, `NearSquareRoot_ScheduleGeneratorSyntaxPublicRun`, `NearSquareRoot_ScheduleGeneratorSyntaxRelease`, `NearSquareRoot_ScheduleGeneratorSyntaxSimulation`, `NearSquareRoot_ScheduleGeneratorSyntaxTransition`, `NearSquareRoot_ScheduleInterpreterAttempt`, `NearSquareRoot_ScheduleInterpreterBudget`, `NearSquareRoot_ScheduleInterpreterCommonBlank`, `NearSquareRoot_ScheduleInterpreterCopy`, `NearSquareRoot_ScheduleInterpreterFencedRollback`, `NearSquareRoot_ScheduleInterpreterInit`, `NearSquareRoot_ScheduleInterpreterOutput`, `NearSquareRoot_ScheduleInterpreterRelease`, `NearSquareRoot_ScheduleInterpreterReset`, `NearSquareRoot_ScheduleInterpreterRestart`, `NearSquareRoot_ScheduleInterpreterRollback`, `NearSquareRoot_ScheduleInterpreterSlotCommonBlank`, `NearSquareRoot_ScheduleInterpreterSlotDispatch`, `NearSquareRoot_ScheduleInterpreterSlotDriver`, `NearSquareRoot_ScheduleInterpreterSlotErase`, `NearSquareRoot_ScheduleInterpreterSlotInstall`, `NearSquareRoot_ScheduleInterpreterSlotInstallCells`, `NearSquareRoot_ScheduleInterpreterSlotInstallDriver`, `NearSquareRoot_ScheduleInterpreterSlotInstallPhase`, `NearSquareRoot_ScheduleInterpreterSlotLayout`, `NearSquareRoot_ScheduleInterpreterSlotLift`, `NearSquareRoot_ScheduleInterpreterSlotPreparation`, `NearSquareRoot_ScheduleInterpreterSlotScaledBroadcast`, `NearSquareRoot_ScheduleInterpreterSlotScaledInstall`, `NearSquareRoot_ScheduleInterpreterSlotScaledRuler`, `NearSquareRoot_ScheduleInterpreterSlotScaledSeed`, `NearSquareRoot_ScheduleInterpreterSlotTracks`, `NearSquareRoot_ScheduleInterpreterSlots`, `NearSquareRoot_ScheduleInterpreterTimed`, `NearSquareRoot_ScheduleInterpreterTrial`, `NearSquareRoot_ScheduleMachine`, `NearSquareRoot_ScheduleMachineRun`, `NearSquareRoot_ScheduleMultiplication`, `NearSquareRoot_ScheduleMultiplicationInputs`, `NearSquareRoot_ScheduleProgram`, `NearSquareRoot_ScheduleProgramLoad`, `NearSquareRoot_ScheduleProgramLoadSpace`, `NearSquareRoot_ScheduleProgramLoader`, `NearSquareRoot_ScheduleProgramReindexRun`, `NearSquareRoot_ScheduleRegisterAlignEffectiveContext`, `NearSquareRoot_ScheduleRegisterDivide`, `NearSquareRoot_ScheduleRegisterLookup`, `NearSquareRoot_ScheduleRegisterLoomBlend`, `NearSquareRoot_ScheduleRegisterLoomMap`, `NearSquareRoot_ScheduleRegisterLoomSeries`, `NearSquareRoot_ScheduleRegisterLoomTranspose`, `NearSquareRoot_ScheduleRegisterSelectEffective`, `NearSquareRoot_ScheduleRegisterSelectSpectator`, `NearSquareRoot_ScheduleRegisterTable`, `NearSquareRoot_ScheduleRegisterTagCoded`, `NearSquareRoot_ScheduleRegisterTagCodedArithmetic`, `NearSquareRoot_ScheduleRegisterTagCodedSpell`, `NearSquareRoot_ScheduleRegisterWitness`, `NearSquareRoot_ScheduleRoundExpose`, `NearSquareRoot_ScheduleRoundExposeBoth`, `NearSquareRoot_ScheduleStagingBank`, `NearSquareRoot_ScheduleStagingCopy`, `NearSquareRoot_ScheduleStagingDigit`, `NearSquareRoot_ScheduleStagingPhases`, `NearSquareRoot_ScheduleStagingPorts`, `NearSquareRoot_ScheduleStagingProduct`, `NearSquareRoot_ScheduleStagingReset`, `NearSquareRoot_ScheduleUniversal`, `NearSquareRoot_ScheduleUniversalRun`, `NearSquareRoot_SynchronizedPermutationBudget`, `NearSquareRoot_SynchronizedPermutationBudgetInput`, `NearSquareRoot_SynchronizedPermutationBudgetNativeTick`, `NearSquareRoot_SynchronizedPhysicalFiber`, `NearSquareRoot_SynchronizedPlacedTables`, `NearSquareRoot_SynchronizedPlacementTape`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E003` and `Def_OAIQ684E004`; the bundles `OAIQ684N000`, `OAIQ684N001`, `OAIQ684N002`, `OAIQ684N003` and `OAIQ684N004` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684N016`.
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
import Definitions.hex_cb.hex_08.Def_OAIQ684N000
import Definitions.hex_41.hex_4d.Def_OAIQ684N001
import Definitions.hex_de.hex_6f.Def_OAIQ684N002
import Definitions.hex_f1.hex_b6.Def_OAIQ684N003
import Definitions.hex_24.hex_6b.Def_OAIQ684N004

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProductRight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space-certified operations on two encoded fields

A call on the second field parks the first on a work register, runs on the
exposed second field, then restores the first. The two moves scan only the
first field. The caller can have parked data on all the work registers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

/-- Apply a bounded task to the second field. Only the parked first field is
scanned during the two moves at the call boundary. -/
theorem BoundedTask.right {I : Type*} {time space : I → ℕ} {input output : I → Tree}
    (h : BoundedTask time space input output) (spectator : I → Tree) :
    BoundedTask (fun i => (spectator i).count + time i) (fun i => space i + (spectator i).count)
      (fun i => .fork (spectator i) (input i)) (fun i => .fork (spectator i) (output i)) := by
  obtain ⟨cmd, C, hc⟩ := h
  refine ⟨splitRoot 0 (fun _ => .pass)
    ((Code.move 0 1 2).join (cmd.join ((Code.move 1 0 2).join (pack 0)))), C + 100, ?_⟩
  intro i env r base hr
  let z := spectator i
  let subcap := base + z.count + C * (space i + 1)
  let depth := (C + 100) * (space i + z.count + 1)
  let cap := base + depth
  have sub := hc i env (pile 1 z r) _ ((show DeckCap base r from hr).pile 1 z)
  change BoundedFits env cmd _ _ _ subcap _ at sub
  have run := sub.choose_spec.2
  have initial : DeckCap subcap (pile 0 (input i) (pile 1 z r)) := run.start
  have finalCap : DeckCap subcap (pile 0 (output i) (pile 1 z r)) := run.finish
  have inputCap := initial
  rw [pile_comm 0 _ r 1 _ (by decide)] at inputCap
  have outputCap := finalCap
  rw [pile_comm 0 _ r 1 _ (by decide)] at outputCap
  have movedCap := inputCap.unpile.pile 0 z
  have backCap := outputCap.unpile.pile 0 z
  have room : subcap + z.count + 42 * z.count + 1 ≤ cap := by
    dsimp only [cap, depth, subcap]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hrmove : 42 * z.count + 1 ≤ depth := by
    dsimp only [depth]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hrsub : C * (space i + 1) + 1 ≤ depth := by
    dsimp only [depth]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have out := BoundedFits.move (i := 0) (j := 1) (u := 2) (by decide) (by decide) z env
    (pile 0 (input i) r) movedCap (cap := cap) (by omega) (depth := 42*z.count) le_rfl
  have back := BoundedFits.move (i := 1) (j := 0) (u := 2) (by decide) (by decide) z env
    (pile 0 (output i) r) outputCap (cap := cap) (by omega) (depth := 42*z.count) le_rfl
  rw [pile_comm 1 _ r 0 _ (by decide)] at out back
  have last := BoundedFits.pack z (output i) r 0 env (depth := depth) (backCap.coverFork.mono (by omega : _ ≤ cap))
  have first := sub.mono le_rfl (by omega : subcap ≤ cap) le_rfl
  have joined := out.join (first.join (back.join last hrmove) hrsub) hrmove
  have all := BoundedFits.pair (c := fun _ => .pass) joined
    (movedCap.coverFork.mono (by omega)) (by omega)
  apply all.mono _ le_rfl le_rfl
  dsimp only [z]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff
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

noncomputable instance instFiniteCell {A F : Type} [Finite A] [Finite F] : Finite (Cell A F) :=
  Finite.of_injective
    (fun v : Cell A F => (v.val, v.fixed, v.origin, v.leftEnd, v.rightEnd))
    (by rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h; simpa using h)

variable {A F : Type}

/-- Clear volatile data, restoring the singleton frontier at the origin. -/
noncomputable def Cell.restore (base : F → A) (v : Cell A F) : Cell A F :=
  { v with val := base v.fixed, leftEnd := v.origin, rightEnd := v.origin }

/-- One fixed scratch head. Every returned operation writes and moves according
to the usual physical multitape transition semantics. -/
noncomputable def restoringRule (base : F → A) : Rule (Cell A F) Phase Unit := fun q read =>
  let v := read ()
  match q with
  | .seekLeft =>
    if v.leftEnd then some (.erase, fun _ => (v, .stay))
    else some (.seekLeft, fun _ => (v, .left))
  | .erase =>
    if v.rightEnd then some (.rewind, fun _ => (v.restore base, .stay))
    else some (.erase, fun _ => (v.restore base, .right))
  | .rewind =>
    if v.origin then some (.done, fun _ => (v, .stay))
    else some (.rewind, fun _ => (v, .left))
  | .done => none

noncomputable def config (q : Phase) (p : ℤ) (f : ℤ → Cell A F) : Config (Cell A F) Phase Unit :=
  ⟨q, fun _ => atHead p f⟩

/-- Standard endpoint and origin markers. -/
noncomputable def marked (l r o : ℤ) (data : ℤ → A) (persist : ℤ → F) (i : ℤ) : Cell A F :=
  ⟨data i, persist i, decide (i = o), decide (i = l), decide (i = r)⟩

/-- `[l,u)` has been cleared; `[u,r]` is awaiting erasure. -/
noncomputable def restoringSweep (base : F → A) (l u : ℤ) (f : ℤ → Cell A F) (i : ℤ) : Cell A F :=
  if l ≤ i ∧ i < u then (f i).restore base else f i

/-- Restrict the source of each step in a trace. This auxiliary relation is
only used to certify the positions of the physical heads. -/
noncomputable def checked (base : F → A) (l r : ℤ) (x : Config (Cell A F) Phase Unit) :=
  if l ≤ (x.tape ()).pos ∧ (x.tape ()).pos ≤ r then advance (restoringRule base) x else none

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-tape fixed-width decoder

Each scan reads a complete code block from tape `false` and advances once per
cell. A decoded bit is written on tape `true`. After the terminal block, the
contiguous output bits guide the return of both physical heads to the origin.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Compact

open IntegerMultiplication TM

variable {A B : Type} (c : Code A)

variable (digit : B → Option Bool) (decode : A → Option Bool) (bit : Bool → B)
    (isBlank : B → Bool)

noncomputable def buf (word : Letters c.width) (k : ℕ) : Letters c.width :=
  fun j => if j.val < k then word j else none

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterTrial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The geometric scheduler's bounded trial on physical tape configurations

A tick consults the finite transition rule once. A stopped run is returned only
when the terminal control state indicates success. The returned configuration
contains the tentative output already written on tape by the candidate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def tapeTick (m : Rule A Q I) (accept : Q → Bool) (x : Config A Q I) :
    Schedule.Tick (Config A Q I) (Config A Q I) :=
  match advance m x with
  | some y => .more y
  | none => if accept x.pc then .done x else .abort

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterTimed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical time slicing of a fixed multitape interpreter

The clock runs on its own tapes. At an outgoing pulse the executor advances
on its own tapes in the very same transition. Its heads and symbols otherwise
stay put. A halt consulted at a pulse finishes the trial immediately. Reaching
the clock's halt without a finished trial signals timeout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Timed

open IntegerMultiplication TM

variable {A Q I B R J : Type}

/-- Local state and symbol alphabets combine into one finite control and
one finite alphabet when the constituent machines have finite controls. -/
noncomputable def pack (x : Config A Q I) (c : Config B R J) :
    Config (A ⊕ B) (Q × R) (I ⊕ J) :=
  ⟨(x.pc,c.pc), Sum.elim (fun i => mapTape Sum.inl (x.tape i))
    (fun j => mapTape Sum.inr (c.tape j))⟩

/-- Both tables read only finite control and the currently scanned symbols.
The two defaults specify actions on noncanonical cross-alphabet reads. -/
noncomputable def rule (a₀ : A) (b₀ : B) (m : Rule A Q I) (p : Rule B R J) (pulse : R → Bool) :
    Rule (A ⊕ B) (Q × R) (I ⊕ J) := fun (q,r) heads => do
  let a := fun i => (heads (.inl i)).elim id (fun _ => a₀)
  let b := fun j => (heads (.inr j)).elim (fun _ => b₀) id
  let (r', co) ← p r b
  if pulse r then
    let (q', wo) ← m q a
    some ((q',r'), actions wo co)
  else
    some ((q,r'), actions (fun i => (a i, .stay)) co)

/-- Instrument the clock's transition with the count of executor consultations. -/
noncomputable def countStep (p : Rule B R J) (pulse : R → Bool) (z : Config B R J × ℕ) :
    Option (Config B R J × ℕ) :=
  (advance p z.1).map (fun d => (d,z.2+(pulse z.1.pc).toNat))

/-- Decode the reason for a stopped combined trial. A clock halt means
timeout. At an earlier halt the state of the candidate determines acceptance. -/
noncomputable def answer (p : Rule B R J) (accept : Q → Bool) (x : Config A Q I) (c : Config B R J) :
    Option (Config A Q I) :=
  if (advance p c).isSome && accept x.pc then some x else none

end Uniform.Timed

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fenced interpreter trial including its physical budget clock

Two additional physical tape heads maintain the binary clock. At an allotted
tick they execute one transition of the interpreter protected by the common
fences. The terminal code distinguishes ordinary output, rejection and timeout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Budget

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable abbrev controller (blank : A) [Fintype I] (m : Rule A Q I) :=
  Timed.rule (blank, false, false) none (Fence.guard m)
    ScheduleClock.PhysicalRule ScheduleClock.physicalPulse

end Uniform.Budget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {A I : Type} [DecidableEq A] (sep blank : A)
  (input : ℤ → A) (work : ℤ → Cell A)

/-- The boundary track of each blank work tape after both sweeps. -/
noncomputable def fenced (blank : A) (n : ℕ) (j : ℤ) : Cell A :=
  (blank, decide (j = -(n : ℤ)), decide (j = (n : ℤ)))

end Uniform.FenceInit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRollback
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Timed-out attempts and physical rollback

On timeout the clock dispatches the current finite control to `entry`.
The rollback rule settles a pending frontier update, then erases all tapes
concurrently. Immutable tracks can contain fence bits or read-only input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Rollback

open IntegerMultiplication TM Reset

variable {A F Q I : Type}

/-- Pending marker update, or independent eraser states for all heads. -/
noncomputable abbrev Control (Q I : Type) := (Q × (I → Bool × Bool)) ⊕ (I → Phase)

/-- Select the rollback entry state by inspecting only the old finite control.
Every head and every symbol is shared with the interrupted attempt. -/
noncomputable def entry (w : Config (Cell A F) (Frontier.Control Q I) I) : Config (Cell A F) (Control Q I) I :=
  ⟨match w.pc with
   | .inl _ => .inr (fun _ => .seekLeft)
   | .inr pending => .inl pending, w.tape⟩

noncomputable def cleaning (x : Config (Cell A F) (I → Phase) I) : Config (Cell A F) (Control Q I) I :=
  ⟨.inr x.pc, x.tape⟩

noncomputable def restoringRule [Fintype I] (m : Rule A Q I) (base : F → A) : Rule (Cell A F) (Control Q I) I
  | .inl pending, h =>
    (Frontier.rule m (.inr pending) h).map fun (_, op) => (.inr (fun _ => .seekLeft), op)
  | .inr q, h =>
    (Parallel.rule (fun _ => Reset.restoringRule base) q h).map fun (q', op) => (.inr q', op)

/-- After rollback all volatile symbols equal the baseline read from the fixed track, with each head at its
own origin and both frontier markers there. -/
noncomputable def restored (base : F → A) (fixed : I → ℤ → F) (origin : I → ℤ) :
    Config (Cell A F) (Control Q I) I :=
  ⟨.inr (fun _ => .done), fun i =>
    Reset.atHead (origin i) (Reset.marked (origin i) (origin i) (origin i)
      (fun p => base (fixed i p)) (fixed i))⟩

end Uniform.Rollback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterFencedRollback
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing immutable restart data and rolling back fenced attempts

During preparation each ordinary write sets both copies of a symbol. A final
stationary transition marks all origins. No snapshot of the initialized tapes
is taken between attempts. The candidate reads and writes one copy during
execution; the rollback rule restores it from the other copy.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Rollback

open IntegerMultiplication TM Reset

variable {A Q U I : Type}

/-- Encoding used for program setup and for the externally loaded bits. -/
noncomputable def duplicate (v : A) : Cell A A := ⟨v,v,false,false,false⟩

noncomputable def snapshot (x : Config A U I) : I → ℤ → A := fun i => (x.tape i).absolute

noncomputable def origins (x : Config A U I) : I → ℤ := fun i => (x.tape i).pos

/-- Same tapes that the frontier-tracking interpreter sees at the first
instruction. The finite control is ready for a dispatch to the candidate. -/
noncomputable def prepared (x : Config A U I) : Config (Cell A A) (Option U) I :=
  ⟨none, (Frontier.config (snapshot x) (origins x) (origins x) (origins x) x).tape⟩

end Uniform.Rollback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRestart
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Returning from an unsuccessful physical attempt

The trial and its rollback run on the same heads. A halting control recognized
as a success retains the tentative output. At rejection or timeout, a physical
transition to the eraser restores the original contents and head positions of
all tapes. Only cells visited by this attempt are scanned.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Restart

open IntegerMultiplication TM

open Rollback (snapshot origins)

variable {A Q I : Type}

noncomputable abbrev Control (Q I : Type) := Frontier.Control Q I ⊕ Rollback.Control Q I

noncomputable def active (x : Config (Reset.Cell A A) (Frontier.Control Q I) I) :
    Config (Reset.Cell A A) (Control Q I) I := ⟨.inl x.pc, x.tape⟩

noncomputable def cleaning (x : Config (Reset.Cell A A) (Rollback.Control Q I) I) :
    Config (Reset.Cell A A) (Control Q I) I := ⟨.inr x.pc, x.tape⟩

noncomputable def accepted (ok : Q → Bool) : Frontier.Control Q I → Bool
  | .inl q => ok q
  | .inr _ => false

noncomputable def resume : Frontier.Control Q I → Rollback.Control Q I
  | .inl _ => .inr (fun _ => .seekLeft)
  | .inr pending => .inl pending

noncomputable def rule [Fintype I] (m : Rule A Q I) (ok : Q → Bool) : Rule (Reset.Cell A A) (Control Q I) I
  | .inl pc, r =>
    match Frontier.rule m pc r with
    | some (q',o) => some (.inl q',o)
    | none =>
      if accepted ok pc then none
      else some (.inr (resume pc), fun i => (r i, .stay))
  | .inr pc, r => (Rollback.restoringRule m id pc r).map (fun (q',o) => (.inr q',o))

noncomputable def start (x : Config A Q I) :=
  active (Frontier.config (snapshot x) (origins x) (origins x) (origins x) x)

noncomputable def retry (x : Config A Q I) := cleaning (Q := Q) (Rollback.restored id (snapshot x) (origins x))

end Uniform.Restart

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the successful tentative product to the literal output tape

The source has frontier and origin marks. Its head first finds the left frontier,
then the original zero position. From there both heads move to the right once per
decoded product bit. Other work tapes stay still. The dedicated output tape
starts blank and ends with the exact bit string at addresses starting at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Copy

open IntegerMultiplication TM

variable {A I : Type} [DecidableEq I]

noncomputable def rule (src : I) (left origin : A → Bool) (decode : A → Option Bool) (bit : Bool → A) :
    Rule A Phase (Option I) := fun q h =>
  let read := h (some src)
  let go q' d := some (q', ops src h (h none) d .stay)
  match q with
  | .seek => if left read then go .rewind .stay else go .seek .left
  | .rewind => if origin read then go .copy .stay else go .rewind .right
  | .copy => (decode read).map fun b => (.copy, ops src h (bit b) .right .right)

noncomputable def config (src : I) (other : I → Tape A) (q : Phase) (p h : ℤ)
    (source dest : ℤ → A) : Config A Phase (Option I) :=
  ⟨q, fun i => match i with
    | none => Reset.atHead h dest
    | some j => if j = src then Reset.atHead p source else other j⟩

/-- Attach a dedicated blank output tape to an existing physical configuration. -/
noncomputable def beginCopy (blank : A) (tape : I → Tape A) : Config A Phase (Option I) :=
  ⟨.seek, fun i => match i with | none => Tape.loaded blank [] | some j => tape j⟩

/-- Read a tentative data bit through the static guard and work/clock symbol tag. -/
noncomputable def readWork {D : Type} (decode : D → Option Bool) : (Fence.Symbol D ⊕ Option Bool) → Option Bool
  | .inl v => decode v.1
  | .inr _ => none

end Uniform.Copy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOCompact
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact time and tape contents of output compaction

A complete blank code block terminates the forward pass. The return pass
counts the contiguous literal output bits, moving the encoded head back by
one block for each bit and for the terminating block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Compact

open IntegerMultiplication TM
open NearSquareRoot.Uniform

variable {A B : Type} (c : Code A) (digit : B → Option Bool) (decode : A → Option Bool)
    (bit : Bool → B) (isBlank : B → Bool) (blank : B)

noncomputable def address (c : Code A) (j : ℕ) : ℤ := (j : ℤ) * c.width

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.fetch_at_split
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single finite interpreter for programs with arbitrary finite control

The interpreted alphabet and number of data heads are common to all programs.
Two extra tapes contain identical transition lists. One head locates a row,
while the other is parked at the origin. A selected branch contains its output
moves and a unary destination row number. Reading these ticks scans the other
copy up to its destination; rewinding the used copy exchanges the two roles.
The transition function itself is independent of the table and state count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type}

noncomputable instance instFiniteTag [Finite A] [Finite I] : Finite (Tag A I) := by
  let _ : Finite TM.Move := Finite.of_injective
    (fun m : TM.Move => match m with | .left => (0 : Fin 3) | .stay => 1 | .right => 2)
    (by intro a b h; cases a <;> cases b <;> simp_all)
  let f : Tag A I → Fin 4 ⊕ ((I → A) × Option (I → A × TM.Move))
    | .origin => .inl 0
    | .row => .inl 1
    | .tick => .inl 2
    | .endCode => .inl 3
    | .branch r o => .inr (r,o)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

noncomputable instance instFinitePhase : Finite Phase := Finite.of_injective
  (fun p : Phase => match p with | .seek => (0 : Fin 4) | .dest => 1 | .skip => 2 | .rewind => 3)
  (by intro a b h; cases a <;> cases b <;> simp_all)

noncomputable def issue (v : Index I → Letter A I) (side : Bool) (pc : PC)
    (a b : TM.Move) (write : Option (I → A × TM.Move)) :
    Option (PC × (Index I → Letter A I × TM.Move)) :=
  some (pc, fun
    | .inl i =>
      match write with
      | none => (v (.inl i), .stay)
      | some o => (.inl (o i).1, (o i).2)
    | .inr j => (v (.inr j), if j = side then a else b))

/-- The only comparison of head symbols tests equality in the fixed finite read tuple. -/
noncomputable def rule [Finite I] [Finite A] (blank : A) :
    TM.Rule (Letter A I) PC (Index I) := by
  classical
  exact fun (side,phase) v =>
    let send := issue v side
    match phase with
    | .seek =>
      match tagAt v side with
      | .branch r op =>
        if r = readData blank v then
          match op with
          | none => none
          | some o => send (side,.dest) .right .right (some o)
        else send (side,.seek) .right .stay none
      | _ => send (side,.seek) .right .stay none
    | .dest =>
      match tagAt v side with
      | .tick => send (side,.skip) .stay .right none
      | _ => send (side,.rewind) .stay .stay none
    | .skip =>
      match tagAt v (!side) with
      | .row => send (side,.dest) .right .stay none
      | _ => send (side,.skip) .stay .right none
    | .rewind =>
      match tagAt v side with
      | .origin => send (!side,.seek) .stay .stay none
      | _ => send (side,.rewind) .left .stay none



noncomputable def updated (d : I → TM.Tape A) (op : Option (I → A × TM.Move)) : I → TM.Tape A :=
  match op with | none => d | some o => fun i => (d i).apply (o i)

/-- A tag unequal to the selected read tuple can be skipped by one transition. -/
noncomputable def branchReads (v : I → A) : Tag A I → Prop
  | .branch r _ => r = v
  | _ => False

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetROMCellsTrace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data-head invariants of physical ROM scans -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication

/-- The physical data bank is unchanged while the two ROM heads navigate. -/
noncomputable def HasBank {A I : Type} (d : I → TM.Tape A) (c : TM.Config (Letter A I) PC (Index I)) :=
  ∀ i, c.tape (.inl i) = dataCell (d i)

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetRead
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a fixed-width code block

Each physical transition reads one cell on every tape, stores that column in
the finite control, and moves right. After exactly one block, decoding the
buffer supplies all symbols under the source heads. The entire sweep leaves
the tape contents unchanged.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A)

/-- Contents of the finite buffer after reading the first `k` columns. -/
noncomputable def bufferAt (T : I → TM.Tape A) (k : ℕ) : I → Letters c.width :=
  fun i d => if d.val < k then c.enc ((T i).view 0) d else none

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tape execution of triangular address changes at arbitrary widths

The selected fields can have any common width (including a width supplied
by the parent call). The header supplies the three spectator shapes and
width, in P192's tree representation. P192's `Fleet` budget charges the
number of records times their width plus a polynomial in the header scale
per record. This term is retained for subsequent payload amortization.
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

noncomputable abbrev domain (i : I) := Keys (P i) (G i) (B i) J (Block b (f i))

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting a variable-width interchange address into equal recursive fields

A leading group and trailing remainder fit around the ordered recursive
fields on each wing. All views tabulate the same bytes. In particular the
spectators in the gap may have arbitrary dimensions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Spindle

variable {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b h f t : ℕ)

noncomputable abbrev value := Block b h × (J → Block b f) × Block b t

variable (P G B : Dims.Tape)

noncomputable abbrev pre := P ++ field b h
noncomputable abbrev gap := field b t ++ (G ++ field b h)
noncomputable abbrev post := field b t ++ B

noncomputable def wings {X Y : Type} {x : Series X} {y : Series Y} {D E : Dims.Tape}
    (side : Slot x D y E) :
    Axis (Path P x G x B) (P ++ D) y (E ++ (G ++ D)) y (E ++ B) :=
  (Axis.both side ((side.exit (Adopt.same (layout B))).enter (Adopt.same (layout G)))).enter
    (Adopt.same (layout P))

end InterchangeFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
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

theorem room_lower (d : Tape) (hs : solid d) : 2 ^ d.length ≤ room d := by
  induction d with
  | nil => simp
  | cons a d ih =>
    rw [List.length_cons, pow_succ', room_cons]
    exact Nat.mul_le_mul (hs a List.mem_cons_self) (ih (solid_cons _ _ |>.mp hs).2)

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePayloadBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Banks of streams with a preserved payload axis

The data layout has one contiguous payload per record. A physical address
change transports the whole payload, whereas a finite table acts on all
payload positions. The child-request predicate records the payload shape
and its alphabet, including for intermediate stage data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangePayloadBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I A B F H : Type} {X D : I → Type} {r : Regime I} {l : I → ℕ}

/-- Every entry of a recursive query has the same payload length and
symbol alphabet as an entry of the parent stage. -/
noncomputable def Good (payload : (i:I) → Series (D i)) (src : F → Tree) (i : I) (t : Tree) :=
  ∃ v : D i → F, t = stripe (payload i) (src ∘ v)

end InterchangePayloadBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePayloadTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A template row for recursive packed records

The child request does not encode the payload length in its address header.
A single temporary row supplies all payload delimiters, even when an
intermediate table has no live input registers. The row is produced by a
linear scan of the initial bank, and its address permutation is always the
identity with zero recursive price.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangePayloadBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I A B F Y M : Type}
  {X D : I → Type}
  {r : Regime I}
  {l : I → ℕ}
  {zone : I → Y → Prop}

/-- Physical template row followed by all semantic register rows. -/
noncomputable def templateRows (s : Series A) : Series (Option A) where
  explore := none :: s.explore.map some
  nodup := List.nodup_cons.mpr ⟨by simp, s.nodup.map (Option.some_injective _)⟩
  complete a := by cases a <;> simp [s.complete]

open NearSquareRoot.Interchange.StageScript

end InterchangePayloadBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRectangle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The common-address contribution of the rectangles. Each rectangle's inner
sum is independent of the destination, so one copy suffices before distribution. -/
noncomputable def rectangleSum (r : B → Rectangle L) (x : L → E) (w : L) : E :=
  ∑ b, if w ∈ (r b).destinations then ∑ v ∈ (r b).sources, x v else 0

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable (r : B → Rectangle L) (I J : H → L)

/-- Scalar sums represented by a rectangle and a rank row at a fixed common address. -/
noncomputable def partialValue (x : L → E) (b : B) : E := ∑ v ∈ (r b).sources, x v

noncomputable def mixedValue (M : Matrix H H K) (x : L → E) : H → E :=
  applyRows M fun i => x (I i) + ∑ b : Incident r true (I i), partialValue r x b

noncomputable def rectangleValue (x : L → E) (y : H → E) (b : B) : E :=
  (∑ i, if J i ∈ (r b).sources then y i else 0) - partialValue r x b

variable {r : B → Rectangle L} (g : Layout r Q Addr) (X : L → Addr → E)

/-- Input rows at a fixed common address. -/
noncomputable def aligned (j : Q) (z : Addr) (v : L) : E := X v ((g.S j v).symm z)

/-- Rectangle sums keep their own address layout. -/
noncomputable def partialBank : (L ⊕ (Q × B)) → Addr → E
  | .inl v, a => X v a
  | .inr (j,b), a => partialValue r (aligned g X j (g.C j b a)) b

noncomputable def mixedBank (M : Matrix H H K) : ((L ⊕ (Q × B)) ⊕ (Q × H)) → Addr → E
  | .inl u, a => partialBank g X u a
  | .inr (j,i), a => mixedValue r I M (aligned g X j a) i

noncomputable def scatterBank (M : Matrix H H K) : ((L ⊕ (Q × L)) ⊕ (Q × B)) → Addr → E
  | .inl (.inl v), a => X v a
  | .inl (.inr (j,w)), a =>
      singletonValue J (mixedValue r I M (aligned g X j (g.T j w a))) w
  | .inr (j,b), a =>
      let x := aligned g X j (g.C j b a)
      rectangleValue r J x (mixedValue r I M x) b

end Interchange.StageRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSignRuns
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Streaming the three comparisons in one interchange fibre

For a fixed value `h` of the early field, the later field runs from zero to
`d-1` with `s` suffix symbols per value. Starting from binary `h,d,s`, this
P192 stack program produces the comparison tags in time linear in the fibre
volume. It uses unary rulers internally. In particular it incurs no binary
arithmetic cost per output position.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSignRuns

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Carry

noncomputable def header (f : Fibre) : Word × Word × Word := (born f.h, born f.d, born f.s)

theorem header_volume : Volume budget (fun f => send (header f)) := by
  refine ⟨12, fun f => ?_⟩
  change (size (header f) : ℝ) ≤ (12:ℕ) * budget f
  unfold header
  simp only [size_prod, size_word]
  unfold budget
  exact_mod_cast (show _ ≤ 12 * ((f.d + 1)*(f.s + 1)) by
    have h := birthLen f.h
    have hd := birthLen f.d
    have hs := birthLen f.s
    have := f.h.isLt
    obtain ⟨ed, es⟩ := enough f
    nlinarith)

noncomputable abbrev Arrives (v : Fibre → Tree) := Carries budget (fun f => send (header f)) v

theorem unary (n : Fibre → ℕ) (v : Word × Word × Word → Word)
    (hv : Easy v) (he : ∀ f, v (header f) = born (n f))
    (hn : ∀ f, n f ≤ (f.d + 1)*(f.s + 1)) : Arrives (fun f => send (tally (n f))) := by
  have h := Carries.func budget_one header_volume v hv
  refine h.sequence ⟨budget_one, _, (rice.on (fun f => v (header f))).conform
    (fun _ => rfl) (fun _ => rfl) (fun f => by simp only [he, birthValue]), 5, ?_⟩
  intro f
  rw [he, birthValue, size_word]
  unfold budget
  exact_mod_cast (show _ ≤ 5 * ((f.d + 1)*(f.s + 1)) by
    have := birthLen (n f)
    have := hn f
    nlinarith)

noncomputable def excess (i : Tally × Tally) : Tally := (cutLists (() :: i.1, i.2)).2

theorem easy_excess : Easy excess :=
  (easy_cut (g := fun i : Tally × Tally => (() :: i.1, i.2)) (by fun_prop)).sndCompose

theorem excess_tally (h d : ℕ) : excess (tally h, tally d) = tally (d - h - 1) := by
  simp [excess, cutLists, tally, Nat.sub_sub]

theorem blocks {A : Type} [Codec A] (c : A) (n : Fibre → ℕ)
    (hn : ∀ f, n f ≤ f.d) (nh : Arrives (fun f => send (tally (n f))))
    (sh : Arrives (fun f => send (tally f.s))) :
    Arrives (fun f => send (List.replicate (n f * f.s) c)) := by
  let row (f : Fibre) := fill c (tally f.s)
  have hr := sh.chain (Carries.func budget_one sh.out (fill c) (easy_fill c Easy.identity))
  have hpair := nh.twice hr
  let inp (f : Fibre) := (tally (n f), row f)
  have gen : Arrives (fun f => send (List.replicate (n f) (row f))) := by
    refine hpair.sequence ⟨budget_one, _, (generate.on inp).conform (fun _ => rfl)
      (fun _ => rfl) (fun f => by simp [inp]), size c + 3, ?_⟩
    intro f
    change ((((tally (n f)).length + 1) * size (row f) : ℕ) : ℝ) + 1 ≤ _
    have hsize : size (row f) = f.s * (size c + 1) + 1 := by
      simp only [row, fill_eq, tally_length]
      generalize f.s = s
      induction s with
      | zero => simp
      | succ s ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega
    rw [hsize, tally_length]
    unfold budget
    exact_mod_cast (show (n f + 1) * (f.s * (size c + 1) + 1) + 1 ≤ _ by
      calc
        _ ≤ (f.d + 1) * (f.s * (size c + 1) + 1) + 1 := by gcongr; exact hn f
        _ ≤ (size c + 3) * ((f.d + 1)*(f.s + 1)) := by nlinarith)
  have hf := gen.chain (Carries.func budget_one gen.out List.flatten Easy.flatten)
  convert hf using 1
  all_goals try with_reducible_and_instances rfl
  funext f
  simp only [row, fill_eq, tally_length]
  congr 1
  induction n f with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← ih, List.replicate_append_replicate, Nat.succ_mul, Nat.add_comm]

set_option maxHeartbeats 600000 in
/-- P192's compositional time bound for the actual stack program. -/
theorem comparison_program {A : Type} [Codec A] (before equal after : A) :
    Carries (fun f : Fibre => (f.d * f.s : ℕ)) (fun f => send (header f))
      (fun f => send (tags before equal after f)) := by
  have hh := unary (fun f => f.h.val) Prod.fst Easy.fst (fun _ => rfl)
    (fun f => f.h.isLt.le.trans (enough f).1)
  have hd := unary Fibre.d (fun i => i.2.1) (by fun_prop) (fun _ => rfl) (fun f => (enough f).1)
  have hs := unary Fibre.s (fun i => i.2.2) (by fun_prop) (fun _ => rfl) (fun f => (enough f).2)
  have hhd := hh.twice hd
  have ha : Arrives (fun f => send (tally (f.d - f.h.val - 1))) := by
    simpa only [excess_tally] using
      hhd.chain (Carries.func (y := fun f => (tally f.h.val, tally f.d)) budget_one
        hhd.out excess easy_excess)
  have hb := blocks before (fun f => f.h.val) (fun f => f.h.isLt.le) hh hs
  have hm := hs.chain (Carries.func budget_one hs.out (fill equal) (easy_fill equal Easy.identity))
  have he := blocks after (fun f => f.d - f.h.val - 1) (fun _ => by omega) ha hs
  have p := (hb.twice hm).twice he
  let arg (f : Fibre) : (List A × List A) × List A :=
    ((List.replicate (f.h.val*f.s) before, fill equal (tally f.s)),
      List.replicate ((f.d-f.h.val-1)*f.s) after)
  change Arrives (fun f => send (arg f)) at p
  let cat (i : (List A × List A) × List A) := i.1.1 ++ i.1.2 ++ i.2
  have hcat : Easy cat := (Easy.left Easy.append).compose Easy.append
  have e : Arrives (fun f => send (cat (arg f))) :=
    p.chain (Carries.func (y := arg) budget_one p.out cat hcat)
  have w := e.times (d := fun f => (f.d * f.s : ℕ)) (fun f => by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by have := f.h.isLt; omega) f.pos)) 4 (fun f => by
    unfold budget
    exact_mod_cast (show _ ≤ 4 * (f.d * f.s) by
      have hd := f.h.isLt
      have hs := f.pos
      have ha : f.d ≤ f.d*f.s := Nat.le_mul_of_pos_right _ hs
      have hb : f.s ≤ f.d*f.s := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith))
  simpa only [cat, arg, fill_eq, tally_length, tags] using w

end InterchangeSignRuns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRuns
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interchange comparison masks in physical record order

A later field of length `d` is compared with the retained rank of an earlier
field. The innermost suffix has arbitrary shape. One P192 program expands the
three runs directly in the product-series order. Its charge is the number of
output records, including every copy on the suffix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SpectralRuns
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Bits IntegerMultiplication.Carry NearSquareRoot.InterchangeSignRuns

noncomputable section

/-- Classify a later-field position by its rank in the physical series. -/
noncomputable def mask {A F : Type} (s : Series F) (h : Fin s.count) (before equal after : A) (x : F) :=
  if s.index x < h then before else if s.index x = h then equal else after

theorem tab_mask {A F : Type} (s : Series F) (h : Fin s.count) (before equal after : A) :
    s.tab (mask s h before equal after) =
      List.replicate h.val before ++ [equal] ++ List.replicate (s.count-h.val-1) after := by
  let f : Fibre := ⟨s.count,1,h,by decide⟩
  apply List.ext_getElem
  · simp only [Series.card, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  intro i hi hj
  let r : Fin s.count := ⟨i, by simpa only [Series.card] using hi⟩
  have hp := tags_at before equal after f r (0 : Fin 1)
  change (tags before equal after f)[r.val * 1 + (0 : ℕ)]? = _ at hp
  simp only [tags, f, Nat.mul_one, Nat.add_zero, List.replicate_one] at hp
  have hget := List.getElem?_eq_getElem hj
  rw [hget] at hp
  rw [s.get _ r]
  simpa only [mask, Equiv.apply_symm_apply] using (Option.some.inj hp).symm

theorem tab_fibre {A F U : Type} (s : Series F) (t : Series U) (ht : 0 < t.count)
    (h : Fin s.count) (before equal after : A) :
    (s.cart t).tab (fun x => mask s h before equal after x.1) =
      tags before equal after ⟨s.count,t.count,h,ht⟩ := by
  rw [Series.grouped]
  have hp (x : F) : t.tab (fun _ => mask s h before equal after x) =
      List.replicate t.count (mask s h before equal after x) := by
    simp [Series.tab, Series.count]
  simp_rw [hp]
  change (s.tab ((List.replicate t.count) ∘ (mask s h before equal after))).flatten = _
  rw [← Series.map_tab, tab_mask]
  simp [tags]

/-- Generate the actual mask in tape order from binary `(h,d,s)`.
 Both the field series and its suffix can vary with the input. -/
theorem fibre_stripe {I A : Type} [Codec A] {F U : I → Type}
    (s : (i : I) → Series (F i)) (t : (i : I) → Series (U i)) (ht : ∀ i, 0 < (t i).count)
    (h : (i : I) → Fin (s i).count) (before equal after : A) :
    Carries (fun i => ((s i).count * (t i).count : ℕ))
      (fun i => send (born (h i), born (s i).count, born (t i).count))
      (fun i => stripe ((s i).cart (t i)) (fun x => send (mask (s i) (h i) before equal after x.1))) := by
  let g (i : I) : Fibre := ⟨(s i).count, (t i).count, h i, ht i⟩
  have hg := (comparison_program before equal after).slide g
  simpa only [Function.comp_def, stripe_eq', tab_fibre (ht := ht _), header, g] using hg

end
end SpectralRuns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralHeaders
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building every comparison fibre from the field and suffix rulers

The early-field rank rulers occupy quadratic space in the field length, which
is available because the field occurs twice. A stack map receives a shared
field and suffix ruler alongside each rank, converts the three rulers to binary,
and runs the comparison generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SpectralHeaders

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Code.Task
open IntegerMultiplication.Carry IntegerMultiplication.Bits IntegerMultiplication.Strip
open NearSquareRoot.SpectralRuns

variable {I A : Type} [Codec A] {H T : I → Type}

/-- Enumerating the ranks of any ordered series produces the same sequence of
unary rulers. -/
theorem rank_stripe {H : Type} (h : Series H) :
    stripe h (fun x => send (tally (h.index x).val)) = send (Iter.lineup (tally h.count)) := by
  rw [stripe_eq', Iter.lined]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  let j : Fin h.count := ⟨i, by simpa only [Series.card] using hi⟩
  rw [h.get _ j]
  simp [j]

noncomputable def binary (x : Tally × Tally × Tally) : Word × Word × Word :=
  (born x.1.length, born x.2.1.length, born x.2.2.length)

theorem binary_easy : Easy binary := by
  unfold binary
  exact (Easy.fst.compose easy_chart).pair
    (((Easy.snd.compose Easy.fst).compose easy_chart).pair
     ((Easy.snd.compose Easy.snd).compose easy_chart))

/-- From unary ranks supplied in order, construct all rows, including the
binary compression of every input header. -/
theorem rows_of_ranks (h : (i : I) → Series (H i)) (t : (i : I) → Series (T i))
    (hh : ∀ i, 0 < (h i).count) (ht : ∀ i, 0 < (t i).count)
    (before equal after : A) {w : I → ℝ} {src : I → Tree}
    (hm : ∀ i, (((h i).count * ((h i).count * (t i).count) : ℕ) : ℝ) ≤ w i)
    (hd : Carries w src (fun i => send (tally (h i).count)))
    (hs : Carries w src (fun i => send (tally (t i).count)))
    (ranks : Carries w src (fun i => stripe (h i) fun x => send (tally ((h i).index x).val))) :
    Carries w src (fun i => stripe (h i) fun x => stripe ((h i).cart (t i)) fun y =>
      send (mask (h i) ((h i).index x) before equal after y.1)) := by
  let volume i := (h i).count * (t i).count
  have positive i : 0 < volume i := Nat.mul_pos (hh _) (ht _)
  have d_bound i : (h i).count ≤ volume i := Nat.le_mul_of_pos_right _ (ht i)
  have s_bound i : (t i).count ≤ volume i := Nat.le_mul_of_pos_left _ (hh i)
  let shared i := (tally (h i).count, tally (t i).count)
  have shared_size i : size (shared i) ≤ 7 * volume i := by
    simp only [shared, size_prod, size_tally, tally_length]
    have := d_bound i
    have := s_bound i
    have := positive i
    omega
  have broadcast : Carries w src (stackRun h fun i _ => send (shared i)) := by
    apply spread h _ (hd.twice (hd.twice hs))
    refine ⟨14, fun i => ?_⟩
    have bound : ((h i).count + 1) * (size (shared i)) ≤ 14 * ((h i).count * volume i) := by
      calc
        _ ≤ (2 * (h i).count) * (7 * volume i) :=
          Nat.mul_le_mul (by have := hh i; omega) (shared_size i)
        _ = _ := by ring
    calc
      _ ≤ 14 * (((h i).count * volume i : ℕ) : ℝ) := by exact_mod_cast bound
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (by norm_num)
  let head3 (i : I) (x : H i) := (tally ((h i).index x).val, shared i)
  have assembled : Carries w src (stackRun h (fun i x => send (head3 i x))) :=
    coalesce h _ _ ranks broadcast
  let allowance (u : Sigma H) : ℝ := volume u.1
  have enough (u : Sigma H) : 1 ≤ allowance u := by
    change (1 : ℝ) ≤ ↑(volume u.1)
    exact_mod_cast (show 1 ≤ volume u.1 from positive _)
  have headerSize : Volume allowance (fun u : Sigma H => send (head3 u.1 u.2)) := by
    refine ⟨11, fun u => ?_⟩
    have e := ((h u.1).index u.2).isLt
    have b : size (head3 u.1 u.2) ≤ 11 * volume u.1 := by
      simp only [head3, shared, size_prod, size_tally, tally_length]
      have := s_bound u.1
      have := d_bound u.1
      have := positive u.1
      omega
    change (size (head3 u.1 u.2) : ℝ) ≤ 11 * (volume u.1 : ℝ)
    exact_mod_cast b
  let rows (i : I) (x : H i) := stripe ((h i).cart (t i)) fun y =>
      send (mask (h i) ((h i).index x) before equal after y.1)
  have perRow : Carries allowance (fun u : Sigma H => send (head3 u.1 u.2))
      (fun u => rows u.1 u.2) := by
    have convert := Carries.func (y := fun u : Sigma H => head3 u.1 u.2)
      enough headerSize binary binary_easy
    apply convert.chain
    simpa only [binary, head3, shared, tally_length] using
      fibre_stripe (fun u : Sigma H => h u.1) (fun u => t u.1) (fun u => ht u.1)
        (fun u => (h u.1).index u.2) before equal after
  apply assembled.chain
  apply (liftoff h (fun i x => send (head3 i x)) rows (fun i => (volume i : ℝ)) perRow).times
    hd.budget 2
  intro i
  have bound := hm i
  change (((h i).count * volume i : ℕ) : ℝ) ≤ w i at bound
  push_cast at bound
  have := hd.budget i
  norm_num
  linarith

end SpectralHeaders

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One spectral conversion on the P192 stack machine

The machine parks the original data and comparison mask, calls the child interchange on
one copy, and zips its returned row with the parked streams. A fixed finite lookup at each
record computes the forward or inverse two-point coordinate change. Equal fields select the
identity operation. The recursive call ledger contains one entry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralStep

open IntegerMultiplication.Code IntegerMultiplication.Strip

/-- A pass over a field list applies one finite lookup and one swapped copy per field. -/
noncomputable def passes {J C R : Type*} [DecidableEq J] [LinearOrder C] [CommRing R]
    (inv : Bool) (half : R) (fields : List J) (f : SwapSpectrum.Row J C R) : SwapSpectrum.Row J C R :=
  fields.foldl (fun g j a => value inv half (direction (a j).1 (a j).2) (g a) (g (SwapSpectrum.swap j a))) f

end InterchangeSpectralStep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralTile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Replicating comparison fibres across spectators

A mask for an early field and a late field first computes one row for each
early value.  Two streaming copies insert a gap and a prefix of arbitrary
sizes.  The work is linear in the number of physical output positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SpectralTile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Code.Task

variable {I : Type}

theorem row_bound {A : Type} (s : Series A) (v : A → Tree) (k : ℕ)
    (hs : 0 < s.count) (hv : ∀ a, (v a).count ≤ k) :
    (stripe s v).count ≤ (k + 2) * s.count := by
  calc
    _ ≤ s.count * (k + 1) + 1 := stripe_size s v k hv
    _ ≤ s.count * (k + 1) + s.count := Nat.add_le_add_left hs _
    _ = _ := by ring

/-- From a tally and one complete flat row, produce an ordered array with a copy
of that row at every position of the outer series. -/
theorem repeatFlat {A B : I → Type} (s : (i : I) → Series (A i))
    (t : (i : I) → Series (B i)) (v : (i : I) → B i → Tree)
    (hs : ∀ i, 0 < (s i).count) (ht : ∀ i, 0 < (t i).count)
    (k : ℕ) (hv : ∀ i b, (v i b).count ≤ k)
    {w : I → ℝ} {src : I → Tree}
    (hp : Carries w src (fun i => Tree.fork (send (tally (s i).count))
      (stripe (t i) (v i))))
    (hm : ∀ i, (((s i).count * (t i).count : ℕ) : ℝ) ≤ w i) :
    Carries w src (fun i => stripe ((s i).cart (t i)) fun a => v i a.2) := by
  apply IntegerMultiplication.Strip.flatten s t
  apply spread s _ hp
  refine ⟨2 * (k + 2), fun i => ?_⟩
  have hrow := row_bound (t i) (v i) k (ht i) (hv i)
  have hprod : ((s i).count + 1) * (stripe (t i) (v i)).count ≤
      (2 * (k + 2)) * ((s i).count * (t i).count) := by
    calc
      _ ≤ (2 * (s i).count) * ((k + 2) * (t i).count) :=
        Nat.mul_le_mul (by have := hs i; omega) hrow
      _ = _ := by ring
  calc
    _ ≤ ((2 * (k + 2) : ℕ) : ℝ) * (((s i).count * (t i).count : ℕ) : ℝ) := by
      exact_mod_cast hprod
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (by positivity)

/-- One genuine stack program, including production and distribution of the gap
tallies, expands the mask to prefix × early × gap × tail order. -/
theorem tile {P H G T : I → Type}
    (p : (i : I) → Series (P i)) (h : (i : I) → Series (H i))
    (g : (i : I) → Series (G i)) (t : (i : I) → Series (T i))
    (v : (i : I) → H i → T i → Tree)
    (pp : ∀ i, 0 < (p i).count) (ph : ∀ i, 0 < (h i).count)
    (pg : ∀ i, 0 < (g i).count) (pt : ∀ i, 0 < (t i).count)
    (k : ℕ) (hv : ∀ i a b, (v i a b).count ≤ k)
    {w : I → ℝ} {src : I → Tree}
    (hm : ∀ i, (((p i).count * ((h i).count * ((g i).count * (t i).count)) : ℕ) : ℝ) ≤ w i)
    (prefixCount : Carries w src (fun i => send (tally (p i).count)))
    (earlyCount : Carries w src (fun i => send (tally (h i).count)))
    (gapCount : Carries w src (fun i => send (tally (g i).count)))
    (rows : Carries w src (fun i => stripe (h i) fun a => stripe (t i) (v i a))) :
    Carries w src (fun i => stripe ((p i).cart ((h i).cart ((g i).cart (t i))))
      fun x => v i x.2.1 x.2.2.2) := by
  let fibre i := (g i).count * (t i).count
  have fibrePos i : 0 < fibre i := Nat.mul_pos (pg i) (pt i)
  have hf i : (((h i).count * fibre i : ℕ) : ℝ) ≤ w i := by
    apply le_trans _ (hm i)
    exact_mod_cast Nat.le_mul_of_pos_left ((h i).count * fibre i) (pp i)
  let copies i := send (tally (g i).count)
  have hcopies i : (copies i).count ≤ 3 * (g i).count := by
    change size (tally _) ≤ _
    rw [size_tally, tally_length]
    have := pg i
    omega
  have manyCopies : Carries w src (stackRun h fun i _ => copies i) := by
    apply spread h _ (earlyCount.twice gapCount)
    refine ⟨6, fun i => ?_⟩
    have copySize : ((h i).count + 1) * (copies i).count ≤ 6 * ((h i).count * fibre i) := by
      calc
        _ ≤ (2 * (h i).count) * (3 * (g i).count) :=
          Nat.mul_le_mul (by have := ph i; omega) (hcopies i)
        _ = 6 * ((h i).count * (g i).count) := by ring
        _ ≤ _ := by
          gcongr
          exact Nat.le_mul_of_pos_right _ (pt i)
    calc
      _ ≤ 6 * (((h i).count * fibre i : ℕ) : ℝ) := by exact_mod_cast copySize
      _ ≤ _ := by exact mul_le_mul_of_nonneg_left (hf i) (by norm_num)
  let f (i : I) (a : H i) := stripe (t i) (v i a)
  let fc (i : I) (a : H i) := Tree.fork (copies i) (f i a)
  let expanded (i : I) (a : H i) := stripe ((g i).cart (t i)) fun b => v i a b.2
  have pairs : Carries w src (stackRun h fc) :=
    coalesce h _ _ manyCopies rows
  let small (a : Sigma H) : ℝ := fibre a.1
  have positive (a : Sigma H) : 1 ≤ small a := by
    change (1 : ℝ) ≤ ↑(fibre a.1)
    exact_mod_cast (show 1 ≤ fibre a.1 from fibrePos _)
  have copyVol : Volume small (fun a : Sigma H => copies a.1) := by
    refine ⟨3, fun a => ?_⟩
    have hg : (g a.1).count ≤ fibre a.1 := Nat.le_mul_of_pos_right _ (pt _)
    change ((copies a.1).count : ℝ) ≤ 3 * (fibre a.1 : ℝ)
    exact_mod_cast (hcopies a.1).trans (Nat.mul_le_mul_left 3 hg)
  have rowVol : Volume small (fun a : Sigma H => f a.1 a.2) := by
    refine ⟨k + 2, fun a => ?_⟩
    have ht : (t a.1).count ≤ fibre a.1 := Nat.le_mul_of_pos_left _ (pg _)
    change ((stripe (t a.1) (v a.1 a.2)).count : ℝ) ≤ ((k+2 : ℕ) : ℝ) * (fibre a.1 : ℝ)
    exact_mod_cast (row_bound (t a.1) _ k (pt _) (hv a.1 a.2)).trans
      (Nat.mul_le_mul_left (k + 2) ht)
  have each : Carries small (fun a : Sigma H => fc a.1 a.2)
      (fun a => expanded a.1 a.2) := by
    apply repeatFlat (fun a : Sigma H => g a.1) (fun a => t a.1) (fun a => v a.1 a.2)
      (fun a => pg a.1) (fun a => pt a.1) k (fun a => hv a.1 a.2)
    · exact Carries.idles positive (copyVol.fork rowVol positive)
    · exact fun _ => le_rfl
  have computed : Carries w src (stackRun h expanded) := by
    apply pairs.chain
    apply (liftoff h fc expanded (fun i => (fibre i : ℝ)) each).times pairs.budget 2
    intro i
    have mulBound := hf i
    rw [Nat.cast_mul] at mulBound
    have := pairs.budget i
    norm_num
    linarith
  have unrolled := IntegerMultiplication.Strip.flatten h (fun i => (g i).cart (t i))
    (fun i x => v i x.1 x.2.2) computed
  apply repeatFlat p (fun i => (h i).cart ((g i).cart (t i)))
    (fun i x => v i x.1 x.2.2) pp _ k (fun i x => hv i x.1 x.2.2)
    (prefixCount.twice unrolled)
  · simpa only [Series.count_cart] using hm
  · intro i
    simp only [Series.count_cart]
    exact Nat.mul_pos (ph _) (fibrePos _)

end SpectralTile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address comparison masks in the physical interchange layout

A compact tape shape determines a unary ruler in time linear in its number of
records. Splitting a pair of distinguished fields out of the physical layout
preserves the order of all records. In this layout the rank comparisons used
by the streaming mask agree with the usual base-`b` integer comparisons.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SpectralMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom

/-- Marks with the earlier field fixed and the later field running in tape order. -/
noncomputable def rankTag {C : Type} (s : Series C) (early late : C) : Ordering :=
  if s.index late < s.index early then .gt else if s.index late = s.index early then .eq else .lt

end SpectralMask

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

/-- Swap the two chosen physical fields, retaining every spectator in place. -/
noncomputable def swapAt (j : J) {P G B : Dims.Tape} {T : Type} (x : Keys P G B J T) : Keys P G B J T :=
  (x.1, Function.update x.2.1 j (x.2.2.2.1 j), x.2.2.1,
    Function.update x.2.2.2.1 j (x.2.1 j), x.2.2.2.2)

variable {R : Type} [CommRing R]

/-- One lookup on an occupied record in the physical address layout. -/
noncomputable def advance {b f : ℕ} {P G B : Dims.Tape} (inv : Bool) (half : R) (j : J)
    (x : Keys P G B J (Block b f) → R) (a : Keys P G B J (Block b f)) : R :=
  InterchangeSpectralStep.value inv half
    (InterchangeSpectralStep.direction (number (a.2.1 j)) (number (a.2.2.2.1 j)))
    (x a) (x (swapAt j a))

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralFibre
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting physical spectral sweeps to the main fields

The selected main pairs are embedded in the complete P192 address, with the
reserve pairs and outer tape positions fixed. A forward sweep, or a reversed
inverse sweep, agrees on each such fibre with the spectral map of the main cube.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeSpectralFibre

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress SwapSpectrum

section Payload

open Interchange StageRoute

variable {X A D L Q U H : Type} {r : U → Rectangle L} {I J : H → L}

/-- Every label and rectangle layout permutes entire physical records. Their
contiguous payload coordinates retain their order. -/
noncomputable def withPayload (D : Type) (g : Layout r Q X) : Layout r Q (X × D) where
  S j v := (g.S j v).prodCongr (Equiv.refl D)
  T j v := (g.T j v).prodCongr (Equiv.refl D)
  C j b := (g.C j b).prodCongr (Equiv.refl D)
  prepareSrc u := (g.prepareSrc u).prodCongr (Equiv.refl D)
  prepareDst u := (g.prepareDst u).prodCongr (Equiv.refl D)
  localSrc j u := (g.localSrc j u).prodCongr (Equiv.refl D)
  localDst j u := (g.localDst j u).prodCongr (Equiv.refl D)
  source_triangle j u := congrArg (fun e : X ≃ X => e.prodCongr (Equiv.refl D)) (g.source_triangle j u)
  target_triangle j u := congrArg (fun e : X ≃ X => e.prodCongr (Equiv.refl D)) (g.target_triangle j u)

end Payload

variable {J C R : Type} {m : ℕ} (slot : Fin m ↪ J)

/-- Fill the main fields with the supplied address and keep the other pairs at
their original values. -/
noncomputable def fill (outside : Address J C) (a : Address (Fin m) C) : Address J C :=
  Function.extend slot a outside

@[simp] theorem fill_slot (outside : Address J C) (a : Address (Fin m) C) (j : Fin m) :
    fill slot outside a (slot j) = a j :=
  slot.injective.extend_apply a outside j

@[simp] theorem fill_outside (outside : Address J C) (a : Address (Fin m) C)
    {k : J} (hk : k ∉ Set.range slot) : fill slot outside a k = outside k :=
  Function.extend_apply' a outside k hk

end InterchangeSpectralFibre

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRepairProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Hermite repair schedule on finite banks of records

The same accounting proof applies to time certificates and to bounded
stack executions. Sequencing adds the costs of both runs. Forking
also adds both costs and retains their outputs in separate registers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace Interchange.RepairProgram

open SwapRepair OAI.LinearAlgebra.FiniteFourier Matrix

variable {I A B C E : Type} {X : I → Type}

variable {K L : Type} [Field K] [Fintype L] {m : ℕ}

noncomputable instance width_ne_zero : NeZero (width m) :=
  ⟨by unfold width primePredictorRows SwapRepair.order countPencilOrder; positivity⟩

end Interchange.RepairProgram

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Releasing a space-bounded tree program to a fixed tape machine

The final copy from the return stack to a distinct output tape takes one step
per output letter. The space limit comes from the peak compiler-stack heights
throughout the execution and covers the copy as well.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication IntegerMultiplication.Code

/-- One finite machine for every input instance, with separate physical time
and visited-cell allowances. -/
noncomputable def TapeRun {X : Type*} (time space : X → ℕ) (input output : X → Tree) : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (sym : Ltr → A) (blank : A) (inp out : I) (start : Q) (m : TM.Rule A Q I),
    Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
    ∀ x, ∃ (load : I → TM.Tape A) (halt : TM.Config A Q I) (t : ℕ),
      load inp = TM.Tape.loaded blank ((input x).spell.map sym) ∧
      (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
      Trace (TM.advance m) ⟨start, load⟩ t halt ∧ TM.advance m halt = none ∧
      TM.whole blank ((output x).spell.map sym) (halt.tape out) ∧ t ≤ time x ∧
      VisitsAtMost m ⟨start, load⟩ t (space x)

/-- The compiler and a single constant are fixed for the entire input family. -/
noncomputable def TapeTask {X : Type*} (time space : X → ℕ) (input output : X → Tree) : Prop :=
  ∃ C : ℕ, TapeRun (fun x => C*(time x+1) + (output x).count)
    (fun x => C*(space x+1)) input output

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the fractional precision from an operand stream

A stored real component has length `96*k+5`. The transducer counts in
groups of 96 bits and emits 70 unary symbols for each complete group,
then appends one symbol. Reading a single record suffices for the entire
stream, including when the right operand has the wider coefficient format.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

noncomputable def counter (_ : Bool) (s : Fin 96) : Fin 96 × Tally :=
  (⟨(s.val+1)%96, Nat.mod_lt _ (by decide)⟩, if s.val = 95 then tally 70 else [])

noncomputable def readFraction (l : List Dusk.Pair) : Tally :=
  () :: (machine counter ((l.headD ([],[])).1, 0)).1

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterWitness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Register bounds for concrete command witnesses

The P192 `Task` and the bounded-space variant both assert the existence of a
command. `Checked` records, for the same command, a bound on the registers it
uses; Lean checks the bound at every introduced command, including all the
branches of each inspection.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code CommonRegisters

/-- A concrete register restriction on the same command that performs the task. -/
noncomputable def Checked (R : ℕ) (P : Cmd → Prop) := ∃ c, Within R c ∧ P c

/-- The original P192 time, input, and output contract at the restricted command. -/
noncomputable abbrev Timed {X : Type*} (R : ℕ) (a : X → ℕ) (p q : X → Tree) :=
  Checked R fun c => ∃ C, ∀ x env, Fits.value env c 0 (p x) (q x) (C*(a x+1))

/-- A register-bounded instance of the P192 linear-time interface. -/
noncomputable abbrev Easy {X Y : Type*} [Codec X] [Codec Y] (R : ℕ) (f : X → Y) :=
  Timed R size send (fun x => send (f x))

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable families of register-bounded linear tree commands

The command file depends effectively on its parameter. The running-time
constant may depend on that same parameter, and the occupied register
indices have a common bound across the entire family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P Q X Y Z : Type} [Primcodable P] [Primcodable Q] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

/-- Time bound for a specified command, including arbitrary parked data. -/
noncomputable def Runs (c : Cmd) (f : X → Y) : Prop :=
  ∃ C : ℕ, ∀ x env, Fits.value env c 0 (send x) (send (f x)) (C*(size x+1))

/-- One uniformly generated linear command per parameter. -/
noncomputable def Family (R : ℕ) (f : P → X → Y) : Prop :=
  ∃ c : P → Cmd, Effective ltr c ∧ ∀ p, Within R (c p) ∧ Runs (c p) (f p)

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A space-aware compiler for the normalized stream grammar

The row type may carry width invariants. On the tape a bank is a shared header
followed by a list of complete serialized rows in order. Parallel composition
splits at a fixed row boundary, parks the sibling while executing each branch,
and joins both results. All of these operations are implemented P192 commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space KernelPass

variable {U H R : Type} {A i j o : ℕ}

variable [Codec H] [Codec R] {l : Layout U H R} {m : Meter U}

/-- Every complete row and the common header fit in the node's reserved storage. -/
structure FitsLayout (m : Meter U) (l : Layout U H R) : Prop where
  header : ∀ u, size (l.header u) ≤ m.arena u
  row : ∀ u r, size (l.store u r) ≤ m.arena u

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChecked
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling only the inputs reached by a rounded Walsh pass

A fixed-point primitive may need a range bound for its accumulator. A serial
composition checks that bound on the rounded output of its first command.
This permits the available headroom to change between instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code KernelPass

variable {U H R : Type} {A i o : ℕ} {l : Layout U H R}

noncomputable def isLeaf : ∀ {i o}, Plan A i o → Bool
  | _, _, .seq _ _ | _, _, .parallel _ _ => false
  | _, _, _ => true

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit structured commands generated from the verified template encoding

A serial node places the right subprogram first. A parallel node cuts its
input after the left subprogram's input width, parks each bank in turn, and
restores output order. Invalid serial widths use the same empty program as
the typed decoder.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh KernelPass.ComputableSyntax

/-- A fixed command with linear execution and live storage on every input. -/
noncomputable def Scans {S T : Type} [Codec S] [Codec T] (c : Cmd) (f : S → T) :=
  ∃ C : ℕ, ∀ a env parked base, DeckCap base parked → BoundedFits env c
    (pile 0 (send a) parked) (pile 0 (send (f a)) parked)
    (C*(size a+1)) (base+C*(size a+1)) (C*(size a+1))

structure BankOK (b : BankCode) (H R : Type) [Codec H] [Codec R] : Prop where
  split : ∀ i, Scans (b.split i) (PhysicalWalshBank.split (H := H) (R := R) i)
  swap : Scans b.swap (Prod.swap : (H × List R) × (H × List R) → _)
  finish : Scans b.finish (fun p : (H × List R) × (H × List R) => PhysicalWalshBank.combine p.swap)

/-- The same stack algebra computes widths, opcodes, and child counts in each
numerical presentation of commands. -/
noncomputable def algebra {C : Type} (A : ℕ) (zero : C) (leaf : Op → C) (join : C → C → C)
    (parallel : ℕ → C → C → C) : Algebra (Shape × C) where
  empty := (Shape.empty,zero)
  leaf op := (Shape.leaf A op,leaf op)
  seq p q := (Shape.seq p.1 q.1, if q.1.1.2 = p.1.1.1 then join q.2 p.2 else zero)
  parallel p q := (Shape.parallel p.1 q.1,parallel p.1.1.1 p.2 q.2)

/-- The plain recursive command constructor operates on the same prefix lists
which the template search certifies and returns. -/
noncomputable def command (b : BankCode) (zero : Cmd) (leaf : ℕ → Op → Cmd) (A : ℕ) (ops : List Op) : Cmd :=
  ((algebra A zero (leaf A) Prog.join b.parallel).parse ops).2


end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effectively generated bank operations

The parallel cut is one fixed scan receiving a unary cut position. The
compiler emits a literal for the cut and places it before the runtime bank.
Thus a single finite set of commands suffices for every template width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh GeneratorSyntax

variable {S T D : Type} [Codec S] [Codec T] [Codec D]

theorem scans_of_fits {c : Cmd} {f : S → T} (C : ℕ)
    (h : ∀ a env r b, DeckCap b r → Fits env c (pile 0 (send a) r) (pile 0 (send (f a)) r) (C*(size a+1))) :
    Scans c f := by
  refine ⟨C+1,fun a env r b hr => ?_⟩
  apply (BoundedFits.of_fits (h a env r b hr) (cap := b+(C+1)*(size a+1))
    (depth := (C+1)*(size a+1)) _ _).mono _ le_rfl le_rfl
  · intro j
    by_cases hj : j = 0
    · subst j; rw [letters_here,List.length_append,Tree.spell_length]
      have := hr 0
      change size a + _ + _ ≤ _
      rw [Nat.succ_mul]; omega
    · rw [pile_far _ _ (Ne.symm hj)]; have := hr j; rw [Nat.succ_mul]; omega
  all_goals rw [Nat.succ_mul]; omega

/-- A fixed easy stack procedure can be hardwired, together with its bound. -/
theorem exists_scanner {f : S → T} (h : Easy f) : ∃ c : Cmd, Scans c f := by
  obtain ⟨c,C,h⟩ := h
  exact ⟨c,scans_of_fits C (fun a env r _ _ => h a env r)⟩

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLookup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite transition tables on a single data register

The table and its command are data. An effective finite numbering of the
states therefore gives an effective command, even when the states and
the table size vary with the chosen template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterLookup
open IntegerMultiplication Code CommonRegisters RegisterWitness

/-- The first matching row, with a fixed default on malformed input. -/
noncomputable def read (table : List (Tree × Tree)) (x : Tree) : Tree :=
  match table with
  | [] => .atom false
  | (u,v)::t => if u = x then v else read t x

end RegisterLookup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPhysicalFiber
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectator coordinates in the flat selected Walsh transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Finset SynchronizedBlocks ShortFourier

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)

noncomputable def highBit (i : Fin box.length) : Fin (box.get i).1 :=
  ⟨(box.get i).1-1, Nat.sub_lt (hb.axisBounds _ (List.get_mem _ i)).1 (by decide)⟩

variable [∀ i, NeZero (modulus box i)]

noncomputable def offFields (active : Finset (Fin (box.length/4)))
    (x y : (i : Fin box.length) → BoxAxis box i) : Prop :=
  ∀ (j : Fin (box.length/4)) (i : Fin (count j)) (q : Fin (box.get (axis j i)).1),
    ¬ (j ∈ active ∧ i = firstAxis j ∧ q = highBit hb _) →
    (field hb _ (x (axis j i))).val.testBit q.val = (field hb _ (y (axis j i))).val.testBit q.val

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixBankLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transposing a fixed bank of streams

The row count is compiled into the program. Each step of the gather zips
one more row onto the address records. In the other direction each step
splits off the first component. The address ruler also determines the
number of empty input tuples when the bank has zero rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace MixBankLayout

open IntegerMultiplication.Code

variable {X α : Type}

noncomputable def align : (i : ℕ) → X → Tally × List (List X) → List (List X)
  | 0, _, p => p.1.map fun _ => []
  | i+1, d, p =>
    (zipFair d [] (p.2.headD [], align i d (p.1, p.2.tail))).map
      fun z => z.1 :: z.2

theorem tail_easy {Y : Type} [Codec Y] : Easy (@List.tail Y) := by
  have h := Easy.listCase ([] : List Y) (Easy.snd : Easy (fun p : Y × List Y => p.2))
  change Easy (fun l : List Y => l.tail)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext l
  cases l <;> rfl

/-- P192 stack program for gathering the entries from all rows. -/
theorem easy_align [Codec X] (i : ℕ) (d : X) : Easy (align i d) := by
  induction i with
  | zero => exact Easy.fst.compose (Easy.const ([] : List X)).mapping
  | succ i ih =>
    have ht : Easy (fun p : Tally × List (List X) => (p.1, p.2.tail)) :=
      Easy.fst.pair (Easy.snd.compose tail_easy)
    have hh : Easy (fun p : Tally × List (List X) => p.2.headD []) :=
      Easy.snd.compose (Iter.leader [])
    exact ((hh.pair (ht.compose ih)).compose (easy_zip d ([] : List X))).compose
      Easy.cons.mapping

/-- P192 stack program for the inverse change of layout. -/
theorem easy_scatter [Codec X] (i : ℕ) (d : X) : Easy (scatter i d) := by
  induction i with
  | zero => exact Easy.const _
  | succ i ih =>
    exact ((Iter.leader d).mapping.pair (tail_easy.mapping.compose ih)).compose Easy.cons

theorem align_bank {i : ℕ} (d : X) (l : List α) (x : α → Fin i → X) :
    align i d (tally l.length, bank l x) = l.map fun c => List.ofFn (x c) := by
  induction i with
  | zero => simp [align, tally]
  | succ i ih =>
    let tail (c : α) (j : Fin i) := x c j.succ
    have eq : bank l x = (l.map fun c => x c 0) :: bank l tail := List.ofFn_succ
    rw [align, eq]
    simp only [List.headD_cons, List.tail_cons, ih, fair, List.map_map]
    apply List.map_congr_left
    intro c _
    exact List.ofFn_succ.symm

theorem row_size [Codec X] (l : List α) (x : α → X) (b : ℕ)
    (h : ∀ a ∈ l, size (x a) ≤ b) :
    size (l.map x) ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun z hz => h z (List.mem_cons_of_mem a hz))
    simp only [List.map_cons, size_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The budget of the gather includes all delimiter symbols and every input record. -/
theorem size_bank_le [Codec X] {i : ℕ} (l : List α) (x : α → Fin i → X) (b : ℕ)
    (h : ∀ a ∈ l, ∀ j, size (x a j) ≤ b) :
    size (bank l x) ≤ i * (l.length * (b + 1) + 2) + 1 := by
  induction i with
  | zero => simp [bank]
  | succ i ih =>
    let tail (a : α) (j : Fin i) := x a j.succ
    have e : bank l x = (l.map fun c => x c 0) :: bank l tail := List.ofFn_succ
    have hh := row_size l (fun c => x c 0) b (fun c hc => h c hc 0)
    have ht := ih tail (fun c hc j => h c hc j.succ)
    rw [e, size_cons, Nat.succ_mul]
    omega

end MixBankLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixBanks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical lifting of fixed record maps to full row banks

A single copy of the width ruler and a unary address count are supplied. The
program copies the ruler once per address, gathers equal-address records,
runs the record map on that address, and then scatters the output rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMixBanks

open IntegerMultiplication.Code NearSquareRoot.MixBankLayout

variable {X Y J : Type} {α : J → Type} [Codec X] [Codec Y]

noncomputable def finish (i o : ℕ) (d : X) (e : Y) (mix : Tally × List X → List Y)
    (p : List Tally × List (List X)) : List (List Y) :=
  scatter o e ((zipFair [] [] (p.1, align i d (ruler p.1, p.2))).map mix)

theorem easy_finish (i o : ℕ) (d : X) (e : Y) (mix : Tally × List X → List Y)
    (hm : Easy mix) : Easy (finish i o d e mix) := by
  have gather := ((Easy.ruler (Easy.fst : Easy (Prod.fst (α := List Tally)
    (β := List (List X))))).pair Easy.snd).compose (easy_align i d)
  exact ((((Easy.fst.pair gather).compose (easy_zip ([] : Tally) ([] : List X))).compose
    hm.mapping).compose (easy_scatter o e))

omit [Codec X] [Codec Y] in
theorem finish_eq {A : Type} {i o : ℕ} (d : X) (e : Y) (mix : Tally × List X → List Y)
    (r : Tally) (l : List A) (x : A → Fin i → X) (y : A → Fin o → Y)
    (hm : ∀ a ∈ l, mix (r, List.ofFn (x a)) = List.ofFn (y a)) :
    finish i o d e mix (List.replicate l.length r, bank l x) = bank l y := by
  have hr : ruler (List.replicate l.length r) = tally l.length := by
    simp [ruler,tally]
  unfold finish
  dsimp only
  rw [hr, align_bank, ← List.map_const' (b := r) (l := l), fair, List.map_map]
  rw [← scatter_columns e l y]
  exact congrArg _ (List.map_congr_left (fun a ha => hm a ha))

theorem size_replicate {Z : Type} [Codec Z] (n : ℕ) (a : Z) :
    size (List.replicate n a) = n * (size a + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih]; ring

/-- Preserve the left input header around a program that consumes it.
Only that header crosses the auxiliary tapes. -/
theorem preserveHeader {I : Type*} (header body reply : I → Tree) (budget : I → ℕ)
    (run : Task budget (fun t => .fork (header t) (body t)) reply) :
    Task (fun t => (header t).count + budget t) (fun t => .fork (header t) (body t))
      (fun t => .fork (header t) (reply t)) := by
  have dup : Task (fun t => (header t).count) (fun t => .fork (header t) (body t))
      (fun t => .fork (header t) (.fork (header t) (body t))) := by
    refine ⟨splitRoot 0 (fun _ => .pass)
      ((clone 0 1 2).join ((pack 0).join ((move 1 0 2).join (pack 0)))),
      100, fun t env r => ?_⟩
    let h := header t
    let b := body t
    have copy := fits_clone (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (by decide) h env (pile 0 b r)
    rw [pile_comm 1 _ r 0 b (by decide)] at copy
    have packBody := fits_pack h b (pile 1 h r) 0 env
    have back := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      h env (pile 0 (.fork h b) r)
    rw [pile_comm 1 _ r 0 _ (by decide)] at back
    exact (fits_pair (copy.join (packBody.join (back.join (fits_pack h (.fork h b) r 0 env))))).mono
      (by dsimp only [h]; omega)
  exact (dup.compose (run.right header)).bound 2 (fun _ => by omega)

variable {i o : ℕ} (d : X) (e : Y) (mix : Tally × List X → List Y)
    (he : Easy mix) (l : (t : J) → List (α t)) (w : J → ℕ)
    (x : (t : J) → α t → Fin i → X) (y : (t : J) → α t → Fin o → Y)
    (B : ℕ) (hx : ∀ t, ∀ a ∈ l t, ∀ j, size (x t a j) ≤ B * (w t + 1))
    (hm : ∀ t, ∀ a ∈ l t, mix (tally (w t + 1), List.ofFn (x t a)) = List.ofFn (y t a))

include d e he hx hm

/-- One P192 command for all widths and address counts. A fixed-sized matrix
can mix any number of addresses with cost linear in their bit volume. -/
theorem mixBanks :
    Task (fun t => ((l t).length + 1) * (w t + 1))
      (fun t => send ((tally (l t).length, tally (w t + 1)), bank (l t) (x t)))
      (fun t => send (bank (l t) (y t))) := by
  let rulers (t : J) := List.replicate (l t).length (tally (w t + 1))
  have gen := (generate (X := Tally)).on fun t => (tally (l t).length, tally (w t + 1))
  simp only [tally_length] at gen
  have h₁ := gen.left fun t => send (bank (l t) (x t))
  have h₂ := (easy_finish i o d e mix he).on fun t => (rulers t, bank (l t) (x t))
  have hs := h₁.compose h₂
  have out (t : J) : finish i o d e mix (rulers t, bank (l t) (x t)) = bank (l t) (y t) :=
    finish_eq d e mix _ (l t) _ _ (hm t)
  simp only [out] at hs
  apply hs.bound (i * (B + 3) + 12)
  intro t
  simp only [rulers, size_prod, size_replicate, size_tally, tally_length]
  have bound := size_bank_le (l t) (x t) _ (hx t)
  ring_nf at bound ⊢
  omega

/-- Grammar packets keep both the address-count and the word-width rulers
through composition of successive mixers. -/
theorem mixBanks_header :
    Task (fun t => ((l t).length + 1) * (w t + 1))
      (fun t => send ((tally (l t).length, tally (w t + 1)), bank (l t) (x t)))
      (fun t => send ((tally (l t).length, tally (w t + 1)), bank (l t) (y t))) := by
  let header (t : J) := send (tally (l t).length, tally (w t + 1))
  have h := preserveHeader header _ _ _ (mixBanks d e mix he l w x y B hx hm)
  apply h.bound 8
  intro t
  change size (tally (l t).length, tally (w t + 1)) + _ + 1 ≤ _
  simp only [size_prod, size_tally, tally_length]
  ring_nf
  omega

/-- Both live data and return-stack depth of a grammar mixer fit in the
encoded bank volume, over and above the caller's parked data. -/
theorem bounded_mixBanks_header :
    Space.BoundedTask (fun t => ((l t).length + 1) * (w t + 1))
      (fun t => ((l t).length + 1) * (w t + 1))
      (fun t => send ((tally (l t).length, tally (w t + 1)), bank (l t) (x t)))
      (fun t => send ((tally (l t).length, tally (w t + 1)), bank (l t) (y t))) := by
  have r := mixBanks_header d e mix he l w x y B hx hm
  apply (Space.BoundedTask.of_time r).bound 1 (i * (B + 3) + 10)
  · intro t
    simp
  · intro t
    change size ((tally (l t).length, tally (w t + 1)), bank (l t) (x t)) + _ + 1 ≤ _
    simp only [size_prod, size_tally, tally_length]
    have bound := size_bank_le (l t) (x t) _ (hx t)
    ring_nf at bound ⊢
    omega

end KernelPassMixBanks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical fixed-coefficient pass on complete banks of complex dyadics

The program is fixed by the coefficient matrix. The address count and the record
width are supplied on two rulers. Encoded records of all input rows enter in
row order and the rounded outputs leave in the same order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication IntegerMultiplication.Code KernelPass MixBankLayout

variable {α : Type} {i o : ℕ}

/-- Serialized rows of fixed-width signed dyadics. -/
noncomputable def markedBank {k w : ℕ} (addresses : List α) (x : α → Fin k → Dusk.Grain w) :
    List (List Dusk.Pair) := bank addresses (fun a j => Dusk.mark (x a j))

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded grid primitives on a shared row-bank header

The packet carries the address-count and record-width rulers for mixing and the
three shape rulers for producing the scale table. A fixed rearrangement places
the required header at the head of the work stack and restores the full header
with the result. Every primitive works on arbitrary admissible intermediate rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

theorem easyWithin {X A B : Type} [Codec A] [Codec B] (b : X → ℕ) {f : A → B}
    (hf : Easy f) (x : X → A) (C : ℕ) (h : ∀ t, size (x t) ≤ C*(b t+1)) :
    BoundedTask b b (fun t => send (x t)) (fun t => send (f (x t))) := by
  apply (BoundedTask.of_time (hf.on x)).bound (C+1) (C+C+1) <;> intro t
  · rw [Nat.succ_mul]; have := h t; omega
  · change size (x t)+size (x t)+1 ≤ _
    rw [Nat.succ_mul, Nat.add_mul]; have := h t; omega

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean gain and numerical accuracy of a selected dyadic scale

The same gain bounds every active address and spectator copy. The truncation
error accounts for every complex record output in the bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleNorm
open IntegerMultiplication KernelPass
variable {q : ℕ} {ι : Type*} [Fintype ι]

noncomputable def gain (t : (Fin q → ZMod 2) → Coefficient) : ℕ :=
  1 + Finset.univ.sup (fun s => (t s).1.natAbs)

noncomputable def action (t : (Fin q → ZMod 2) → Coefficient) (key : ι → Fin q → ZMod 2)
    (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun z => (value (t (key z)) : ℂ) * v z

end KernelScaleNorm

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridMixNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accuracy and headroom of the physical mix on a finite row of records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication PhysicalWalsh KernelPass KernelPassMix Finset
open scoped BigOperators

variable {a i o : ℕ} {U F J : Type} [Fintype J]

/-- A simultaneous bound on the absolute row sums of the fixed dyadic table. -/
noncomputable def mixGain (c : Fin o → Fin i → Coefficient) : ℕ :=
  ∑ b, ∑ j, (c b j).1.natAbs

/-- Ideal linear combination on whole Euclidean rows. -/
noncomputable def idealMixRow (c : Fin o → Fin i → Coefficient)
    (v : Fin i → EuclideanSpace ℂ J) (b : Fin o) : EuclideanSpace ℂ J :=
  ∑ j, (value (c b j) : ℂ) • v j

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded forward-error propagation through an arbitrary physical plan

The two operations interpret exactly the same syntax on record rows and ideal
rows. Serial evaluation checks the next guard on the actual rounded bank.
Parallel evaluation splits and concatenates banks in the compiler's order.
The factor depends only on the frozen template and its primitive gains.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open KernelPass

variable {A : ℕ} {U H R H' R' : Type}
variable {l : Layout U H R} {v : Layout U H' R'}

noncomputable abbrev LeafFactor (A : ℕ) := ∀ {i o}, Plan A i o → ℕ

/-- A strictly positive, dimension-independent numerical budget for the plan. -/
noncomputable def numericalFactor (cost : LeafFactor A) : ∀ {i o}, Plan A i o → ℕ
  | _, _, .seq p q => numericalFactor cost p * (numericalFactor cost q + 1)
  | _, _, .parallel p q => max (numericalFactor cost p) (numericalFactor cost q)
  | _, _, p => cost p + 1

variable (u : U)
  (rowSize : v.Row u → ℝ)
  (gap : l.Row u → v.Row u → ℝ)

noncomputable def BankBall {n : ℕ} (x : Rows l u n) (y : Rows v u n) (B e : ℝ) : Prop :=
  ∀ j, rowSize (y j) ≤ B ∧ gap (x j) (y j) ≤ e

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def idealLayout : Layout Shape Unit Unit where
  Row := fun _ => IdealRow
  header := fun _ => ()
  store := fun _ _ => ()

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChildLanes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing complete spectator blocks into recursive Walsh lanes

For a fixed number `W` of lanes the parent stream visits group `g`, then lane
`j`, then the consecutive records of its block. The child bank stores one
entire row per `j`. The two programs convert these layouts with bounded
linear scans, using a shared unary block-length header.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ChildLanes

open IntegerMultiplication Code MixBankLayout

variable {A G I : Type} {W : ℕ}

noncomputable def split (W : ℕ) (p : List Tally × List A) : List (List A) :=
  let blocks := (Piecework.segment ((p.1.map (List.replicate W)).flatten) p.2).1
  let groups := (Piecework.segment (p.1.map (fun _ => tally W)) blocks).1
  (scatter W [] groups).map List.flatten

noncomputable def cutRows (W : ℕ) (p : List Tally × List (List A)) : List (List (List A)) :=
  List.ofFn fun j : Fin W => (Piecework.segment p.1 (Iter.pick [] (p.2, tally j.val))).1

noncomputable def merge (W : ℕ) (p : List Tally × List (List A)) : List A :=
  ((align W [] (ruler p.1, cutRows W p)).flatten).flatten

theorem split_easy [Codec A] (W : ℕ) : Easy (split (A := A) W) := by
  have rep : Easy (fun r : Tally => List.replicate W r) := by
    have h := Toom.easy_ofFn (fun _ : Fin W => id (α := Tally)) (fun _ => Easy.identity)
    simpa only [id_eq, List.ofFn_const] using h
  have widths : Easy (fun p : List Tally × List A => (p.1.map (List.replicate W)).flatten) :=
    (Easy.fst.compose rep.mapping).compose Easy.flatten
  have phases : Easy (fun p : List Tally × List A => p.1.map (fun _ => tally W)) :=
    Easy.fst.compose (Easy.const (tally W)).mapping
  exact ((Piecework.easySegment phases (Piecework.easySegment widths Easy.snd).fstCompose).fstCompose.compose
    (easy_scatter W ([] : List A))).compose Easy.flatten.mapping

theorem merge_easy [Codec A] (W : ℕ) : Easy (merge (A := A) W) := by
  have cuts : Easy (cutRows (A := A) W) := by
    apply Toom.easy_ofFn
    intro j
    have row : Easy (fun p : List Tally × List (List A) => Iter.pick [] (p.2,tally j.val)) :=
      (Easy.snd.pair (Easy.const (tally j.val))).compose (Iter.facile [])
    exact (Piecework.easySegment Easy.fst row).fstCompose
  exact ((((Easy.ruler (Easy.fst : Easy (Prod.fst (α := List Tally) (β := List (List A))))).pair cuts).compose
    (easy_align W ([] : List A))).compose Easy.flatten).compose Easy.flatten

theorem replicate_map_length (l : List G) (block : G → List A) (R : ℕ)
    (h : ∀ g ∈ l, (block g).length = R) :
    (l.map block).map (tally ∘ List.length) = List.replicate l.length (tally R) := by
  rw [← List.map_const' (l := l), List.map_map]
  exact List.map_congr_left (fun g hg => congrArg tally (h g hg))

theorem split_stream (l : List G) (block : G → Fin W → List A) (R : ℕ)
    (h : ∀ g ∈ l, ∀ j, (block g j).length = R) :
    split W (List.replicate l.length (tally R),stream l block) = rows l block := by
  let cols := l.map (fun g => List.ofFn (block g))
  let rulers := List.replicate l.length (tally R)
  have hblocks : cols.flatten.map (tally ∘ List.length) = (rulers.map (List.replicate W)).flatten := by
    unfold cols rulers
    rw [← List.map_const' (b := tally R) (l := l), List.map_flatten]
    apply congrArg List.flatten
    simp only [List.map_map, Function.comp_def, List.map_ofFn]
    apply List.map_congr_left
    intro g hg
    simp only [h g hg, List.ofFn_const]
  have hgroups : cols.map (tally ∘ List.length) = rulers.map (fun _ => tally W) := by
    simp only [cols,rulers,List.map_map,Function.comp_def,List.length_ofFn,List.map_const',List.map_replicate]
  have s₁ := Piecework.prescribed cols.flatten
  have s₂ := Piecework.prescribed cols
  rw [hblocks] at s₁
  rw [hgroups] at s₂
  change (scatter W [] (Piecework.segment (rulers.map (fun _ => tally W))
    (Piecework.segment (rulers.map (List.replicate W)).flatten cols.flatten.flatten).1).1).map _ = _
  rw [s₁,s₂]
  exact congrArg (List.map List.flatten) (scatter_columns [] l block)

theorem merge_rows (l : List G) (block : G → Fin W → List A) (R : ℕ)
    (h : ∀ g ∈ l, ∀ j, (block g j).length = R) :
    merge W (List.replicate l.length (tally R),rows l block) = stream l block := by
  have cuts : cutRows W (List.replicate l.length (tally R), rows l block) = bank l block := by
    simp only [cutRows, rows, bank, List.map_ofFn, Iter.entry]
    apply congrArg List.ofFn
    funext j
    have h' := Piecework.prescribed (l.map (fun g => block g j))
    rw [replicate_map_length l _ R (fun g hg => h g hg j)] at h'
    exact congrArg Prod.fst h'
  unfold merge
  simp only [cuts, ruler, List.map_replicate]
  change (align W [] (tally l.length, bank l block)).flatten.flatten = _
  rw [align_bank]
  rfl

theorem size_copies {Z : Type} [Codec Z] (n : ℕ) (r : Z) :
    size (List.replicate n r) = n * (size r + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih]; ring

theorem usingCuts {P Q : Type} [Codec P] [Codec Q]
    (f : List Tally × P → Q) (hf : Easy f) (n R : I → ℕ) (x : I → P) :
    let h t := (tally (n t),tally (R t))
    let cost t := size (x t) + (n t + 1) * (R t + 1)
    Space.BoundedTask cost cost (fun t => send (h t, x t))
      (fun t => send (h t, f (List.replicate (n t) (tally (R t)), x t))) := by
  intro h cost
  have gen := (generate (X := Tally)).on h
  simp only [h,tally_length] at gen
  have body := (gen.left fun t => send (x t)).compose
    (hf.on fun t => (List.replicate (n t) (tally (R t)), x t))
  have body' : Task cost (fun t => .fork (send (h t)) (send (x t)))
      (fun t => send (f (List.replicate (n t) (tally (R t)), x t))) := by
    apply body.bound 5
    intro t
    simp only [cost, size_prod, size_copies, size_tally, tally_length]
    ring_nf
    omega
  have both := KernelPassMixBanks.preserveHeader (send ∘ h) _ _ _ body'
  apply (Space.BoundedTask.of_time both).bound 8 16 <;> intro t
  · change size (h t) + cost t + 1 ≤ _
    simp only [h,cost,size_prod,size_tally,tally_length]
    ring_nf
    omega
  · change size (h t, x t) + (size (h t) + cost t) + 1 ≤ _
    simp only [h,cost,size_prod,size_tally,tally_length]
    ring_nf
    omega

variable [Codec A] {α : I → Type}

/-- Physically split the one-row stream into `W` aligned child lanes. Both
rulers are retained and usable by the child-call header adapter. -/
theorem splitTask (l : (t : I) → List (α t)) (block : (t : I) → α t → Fin W → List A)
    (R : I → ℕ) (lengths : ∀ t, ∀ a ∈ l t, ∀ j, (block t a j).length = R t) :
    let h t := (tally (l t).length,tally (R t))
    let cost t := size (stream (l t) (block t)) + ((l t).length+1)*(R t+1)
    Space.BoundedTask cost cost (fun t => send (h t, stream (l t) (block t)))
      (fun t => send (h t, rows (l t) (block t))) := by
  intro h cost
  simpa only [split_stream _ _ _ (lengths _)] using
    (usingCuts (split W) (split_easy W) (fun t => (l t).length) R (fun t => stream (l t) (block t)))

/-- Physically merge the child bank back into one row. -/
theorem mergeTask (l : (t : I) → List (α t)) (block : (t : I) → α t → Fin W → List A)
    (R : I → ℕ) (lengths : ∀ t, ∀ a ∈ l t, ∀ j, (block t a j).length = R t) :
    let h t := (tally (l t).length,tally (R t))
    let cost t := size (rows (l t) (block t)) + ((l t).length+1)*(R t+1)
    Space.BoundedTask cost cost (fun t => send (h t, rows (l t) (block t)))
      (fun t => send (h t, stream (l t) (block t))) := by
  intro h cost
  simpa only [merge_rows _ _ _ (lengths _)] using
    (usingCuts (merge W) (merge_easy W) (fun t => (l t).length) R (fun t => rows (l t) (block t)))

end PhysicalWalsh.ChildLanes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshLaneIndex
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses and encoded volume of recursive Walsh lanes

The parent stream has physical axes `(group, lane, record)`. Splitting keeps
`(group, record)` contiguous in each lane. Both layouts use the usual
quotient and remainder of the least significant rectangular coordinate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ChildLanes

open IntegerMultiplication Code

variable {A : Type} {n W R : ℕ}

/-- Framed storage for all child rows, including every row delimiter. -/
theorem size_rows_rect [Codec A] (x : Fin n → Fin W → Fin R → A) (w : ℕ)
    (hw : ∀ g j b, size (x g j b) ≤ w) :
    size (rows (List.finRange n) (fun g j => List.ofFn (x g j))) ≤ W*(n*R*(w+1)+2)+1 := by
  rw [rows_rect]
  apply PhysicalWalshBank.size_cells_le _ _ (fun j c => hw _ _ _)

end PhysicalWalsh.ChildLanes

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

noncomputable abbrev Cuts := Tally × Tally

noncomputable def before (z : (Cuts × Tally) × List Dusk.Pair) := ((z.1.1,z.2), z.1.2)
noncomputable def after (z : (Cuts × List Dusk.Pair) × Tally) := ((z.1.1, z.2), z.1.2)

noncomputable def prepareMix (z : (Cuts × List (List Dusk.Pair)) × Tally) :=
  (((ruler (z.1.2.headD []),z.2),z.1.2),z.1.1)
noncomputable def restoreCuts (z : ((Tally × Tally) × List (List Dusk.Pair)) × Cuts) :=
  ((z.2,z.1.2),z.1.1.2)

theorem before_easy : Easy before := by unfold before; fun_prop
theorem after_easy : Easy after := by unfold after; fun_prop
theorem mix_setup : Easy prepareMix := by
  have first : Easy (fun z : (Cuts × List (List Dusk.Pair)) × Tally => z.1.2.headD []) :=
    (Easy.fst.compose Easy.snd).compose (Iter.leader _)
  exact ((first.ruler.pair Easy.snd).pair (Easy.fst.compose Easy.snd)).pair (Easy.fst.compose Easy.fst)
theorem restore_easy : Easy restoreCuts := by unfold restoreCuts; fun_prop

variable {I : Type}
  (P B w : I → ℕ)

noncomputable def fieldHeader (t : I) := ((tally (P t), tally (B t)), tally (w t+1))

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical stability at a terminal recursive Walsh node

The prefix and suffix fields select the physical records in the two-bit leaf.
All spectator copies contribute to the Euclidean norm. A headroom bound on
this finite row establishes the actual recursive guard and identifies the
stored tape records with the rounded arithmetic used by the recursion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication PhysicalWalshBase SynchronizedPadding KernelPass
noncomputable section

noncomputable abbrev baseSize (s : Shape) := s.pref * 4 * s.suff

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRecursion
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing a finite Walsh program under a recursive call

Each recursive request consists of one tag followed by its serialized bank. The
fixed program reads the tag, executes the base or template command, and returns
to the caller. The environment supplied to the template certifies actual jumps
to this same program on strictly smaller widths. The template may issue any
fixed number of calls on data computed by earlier calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

namespace RecSpec
variable {X U : Type*} (d : RecSpec X U)

/-- Availability of the recursive entry point at the head of the lexical environment. -/
noncomputable def meter : Meter U where
  scan := d.scan
  arena := d.arena
  arena_le := d.arena_le
  permit env u t s := ∀ y, d.child u (d.world y) → ∀ p b, DeckCap b p →
    BoundedFits env (.again 0) (pile 0 (d.query y) p) (pile 0 (d.reply y) p) t (b+s) s

end RecSpec
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective geometry of a recursive Walsh piece

A compact descriptor stores the level, active bit count, and word width in
unary, and both spectator lengths in binary. From this descriptor one fixed
tape program computes the new descriptor for a given child slot. Unary layout
rulers used by a bank pass can be expanded separately at their encoded size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh

variable (A W : ℕ)

/-- Spectator and word-size rulers for the four-point base transform. -/
noncomputable def baseHeader (s : Shape) := ((tally s.pref, tally s.suff), tally (s.w+1))

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open PhysicalWalshBase (fieldHeader fieldVolume)

noncomputable abbrev BaseWire := (Tally × Tally) × Tally

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the rounded sweep at the individual piece rates

All levels operate on the same padded volume. The time sums their costs with
the exact multiplicities emitted by the schedule. The space takes the largest
single-piece area together with the polynomial-size geometry setup.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

noncomputable def sweepVolume (A W k s w : ℕ) : ℝ := (extent A W k s : ℝ)*(w+1)

noncomputable def stageClock (A W calls : ℕ) (ρ B : ℝ) (L P : ℕ → ℝ) (k s w j : ℕ) : ℕ :=
  ⌊B*L w*sweepVolume A W k s w*((2:ℝ)*(A:ℝ)^j)^ρ + P w*(calls+1:ℝ)^j⌋₊

noncomputable def sweepArena (A W : ℕ) (c : ℝ) (P : ℕ → ℝ) (k s w : ℕ) : ℕ :=
  max (extent A W k s*(4*(w+1)+4)+1) ⌊2*c*sweepVolume A W k s w+(s+1:ℝ)*P w⌋₊

noncomputable def sweepSpace (A W : ℕ) (c : ℝ) (P : ℕ → ℝ) (C d k s w : ℕ) : ℕ :=
  C*(k+s+w+1)^d + sweepArena A W c P k s w

noncomputable def sweepTime (A W calls : ℕ) (ρ B c : ℝ) (L P : ℕ → ℝ) (C d k s w : ℕ) : ℕ :=
  let G := sweepSpace A W c P C d k s w
  2*(G+1) + ∑ j : Fin (walshPieceDigits A s).length,
    (walshPieceDigits A s).get j * (stageClock A W calls ρ B L P k s w j+G+1)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tables on physical cells of a borrowing batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing
noncomputable section
variable {a b c r : ℕ}

/-- The phase at each physical cell is one unless the inverse address table
finds a local entry. -/
noncomputable def placedPhase (r : ℕ) (j : Fin 15) (d : ℕ → ℂ) (p : Fin b × (Fin a ⊕ Fin c)) : ℂ :=
  ((cellLookup r j p).map (fun z => d z.2)).getD 1

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacementTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape evaluation of borrowing-batch addresses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing
open IntegerMultiplication Code Strip Staff

variable {J : Type} {s : Regime J} {start v a r i flat phys : J → ℕ}

/-- Unary pair encoding of the partial inverse of a borrowing placement. -/
noncomputable def encodeLookup (q : Option (ℕ × ℕ)) : Option (Tally × Tally) :=
  q.map fun p => (tally p.1, tally p.2)

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space and stage count for the global block-permutation slots

There are no external controls in a synchronized Fourier permutation slot.
Each batch budgets the actual other bits of its blocks, two guard chunks with
one leading spacer each, and disjoint high and low reserves for row headers
and packed payloads. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter Controlled

noncomputable def passes (d k : ℕ) := stageSchedule (batches d k) (2*width k)

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseStream
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- All successive prefix tapes, including the seed tape. -/
noncomputable def streams (step : β → α → β) (prefixes : List β) : List (List α) → List (List β)
  | [] => [prefixes]
  | table :: rest => prefixes :: streams step (extend step prefixes table) rest

/-- Independent address enumeration with the most significant block first. -/
noncomputable def addresses : List (List α) → List (List α)
  | [] => [[]]
  | table :: rest => table.flatMap fun x => (addresses rest).map (x :: ·)

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionScaledChirp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the scaled chirp multiplier as a rational pair

The scalar compression factor is the imaginary part of the primitive root of
order 516. The normalized Bluestein sum and this one fixed-angle root can
both be passed as finite dyadic records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Strip Staff Carry Dusk Brief

/-- Exact rational coordinates carried by a finite dyadic record. -/
noncomputable def grainRat (p : ℕ) {w : ℕ} (x : Grain w) : ℚ × ℚ :=
  ((Grid.aspect x).re / (2 : ℚ) ^ p, (Grid.aspect x).im / (2 : ℚ) ^ p)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordAdjoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open IntegerMultiplication Code Dusk Grid Star Strip
open ComplexConjugate

noncomputable def adjointGrain {w : ℕ} (b : Bool) (x : Grain w) : Grain w :=
  bif b then ⟨x.re,-x.im⟩ else x

noncomputable def adjointWord (i : Bool × Dusk.Pair) : Dusk.Pair :=
  bif i.1 then (i.2.1, shade i.2.2) else i.2

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionOuterChirp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time setup for the three outer chirp diagonals

A short Fourier axis uses a positive quadratic phase at both ends of its
padded convolution. Restoring the borrowed coordinates uses the two
parity-corrected phases. Each entire row is generated in coordinate order,
including signed angle reduction and fixed-point rounding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication Code Strip Staff Carry Brief Dusk Grid

noncomputable def OuterChirp.numerator (kind : OuterChirp) (a j : ℕ) : ℤ :=
  match kind with
  | .bluestein => (j : ℤ)^2
  | .periodic => (j : ℤ)^2 + (a % 2 : ℕ) * (j : ℤ)
  | .reflected => (j : ℤ)^2 - (a % 2 : ℕ) * (j : ℤ)

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {J : Type} {s : Regime J} {bits : J → ℕ} {q : J → SlotQuery}

noncomputable def innerRank (q : SlotQuery) : Fin q.axis :=
  ⟨q.rank.val % q.axis, Nat.mod_lt _ q.axis_pos⟩

noncomputable def revPos (q : SlotQuery) := q.width - (q.arg + 1)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridInstruction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem selectedPos (hb : BoxShape.Valid k l b) (j : Fin (b.length/4)) (t : Fin (count j)) :
    0 < BoxFin.modulus b (axis j t) := by
  have H := (hb.axisBounds _ (List.get_mem b (axis j t))).2.2.1
  unfold BoxFin.modulus
  omega

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridAddressLookup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address order of the generated phase table

The first supplied local table is the most significant (outermost) coordinate
of the generated coefficient stream. Reversing the natural list of axis
tables puts the least significant axis first in the physical address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream
variable {α : Type*}

@[simp] theorem length_addresses (rows : List (List α)) :
    (addresses rows).length = (rows.map List.length).prod := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp [addresses, List.length_flatMap, ih]

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A four-lane gate on two physical address bits

With arbitrary prefix, gap and suffix spectators, two pairs of rectangular
cuts expose the four possible bit pairs. Each resulting list keeps the common
spectator order. A fixed finite rewiring followed by the inverse cuts performs
one gate with time and peak storage linear in the encoded rectangle.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code
open ChildLanes (stream rows)

noncomputable abbrev Cuts := List Tally × List Tally
noncomputable abbrev Header := (Tally × Tally) × (Tally × Tally)

noncomputable def header (P G B : ℕ) : Header := ((tally P,tally (G*2*B)),tally (P*G),tally B)
noncomputable def cuts (P G B : ℕ) : Cuts := (List.replicate P (tally (G*2*B)),List.replicate (P*G) (tally B))

noncomputable def side {R : Type} (j : Fin 2) (xs : List (List R)) := Iter.pick [] (xs,tally j.val)

noncomputable def expose {R : Type} (s : Cuts × List R) : List (List (List R)) :=
  let hi := ChildLanes.split 2 (s.1.1,s.2)
  List.ofFn fun h : Fin 2 => ChildLanes.split 2 (s.1.2,side h hi)

noncomputable def gather {R : Type} (s : Cuts × List (List (List R))) : List R :=
  ChildLanes.merge 2 (s.1.1,List.ofFn fun h : Fin 2 => ChildLanes.merge 2 (s.1.2,side h s.2))

noncomputable def rewire {R : Type} (σ : Bits2 → Bits2) (s : List (List (List R))) :=
  List.ofFn fun h : Fin 2 => List.ofFn fun l : Fin 2 => side (σ (h,l)).2 (side (σ (h,l)).1 s)

noncomputable def middle {R : Type} (σ : Bits2 → Bits2) (s : Cuts × List R) :=
  gather (s.1,rewire σ (expose s))

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementarySchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Words := Bits.Word × Bits.Word × Bits.Word

end PhysicalWalshNode.ElementarySchedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeXorBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem window_bit (src dst w n i : ℕ) :
    (window src dst w n).testBit i = if dst ≤ i ∧ i < dst+w then
      Bool.xor (n.testBit i) (n.testBit (i-dst+src)) else n.testBit i := by
  simp only [window, Nat.testBit_xor,Nat.testBit_mul_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases lo : dst ≤ i
  · by_cases hi : i < dst+w
    · simp [lo,hi,show i-dst < w by omega]
    · simp [lo,hi,show ¬ i-dst < w by omega]
  · simp [lo]

theorem offset_apart {a : ℕ} {i j : Fin (a+1)} (h : i ≠ j) (L : ℕ) :
    offset L i + L ≤ offset L j ∨ offset L j + L ≤ offset L i := by
  have hi := i.isLt
  have hj := j.isLt
  have nh : i.val ≠ j.val := fun h' => h (Fin.ext h')
  unfold offset
  simp only [← Nat.succ_mul]
  rcases lt_or_gt_of_ne nh with less|more
  · exact Or.inr (Nat.mul_le_mul_right L (by omega))
  · exact Or.inl (Nat.mul_le_mul_right L (by omega))

/-- A step on the current record maps its ordinal back through this single
toggle and then through the earlier low positions. -/
theorem window_single {src dst L j : ℕ} (disjoint : src+L ≤ dst ∨ dst+L ≤ src) (bound : j<L) (n : ℕ) :
    window src dst j (single src dst j n) = window src dst (j+1) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [window_bit,window_bit,single_bit,single_bit]
  by_cases same : i=dst+j
  · subst i
    simp [Nat.add_comm]
  · by_cases lo : dst ≤ i ∧ i<dst+j
    · have hi : dst ≤ i ∧ i<dst+(j+1) := by omega
      have clean : i-dst+src ≠ dst+j := by omega
      simp [same,clean,lo,hi]
    · have hi : ¬(dst ≤ i ∧ i<dst+(j+1)) := by omega
      simp [same,lo,hi]

end XorBits
end PhysicalWalshNode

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

noncomputable def header (z : Geometry) := (tally z.pre, tally z.gap, tally z.wing)

end Geometry

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatching a physical row by its two encoded opcode bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate Space FixedPoint DigitPacking SynchronizedLayers SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord SynchronizedPadding Matrix

set_option maxRecDepth 3500
noncomputable section

noncomputable def classify (bits : Bool × Bool) : Kind :=
  if bits.1 then .walsh else if bits.2 then .diagonal else .permutation

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time folds of an effectively indexed sequence of commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

/-- Emits the last selected step first, as required by a right fold. -/
noncomputable def unroll (s : P × ℕ → Cmd) (p : P) : ℕ → Cmd
  | 0 => .pass
  | n+1 => (s (p,n)).join (unroll s p n)

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the physical row arithmetic from a literal instruction

The same fixed suite of sign, addition, shift, and packing commands serves
every instruction. The numerical weights determine how many additions to
emit, and the matrix dimensions determine how many columns and rows to emit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelEffectiveFamily Filter

noncomputable abbrev Fixed (R : ℕ) {X Y : Type} [Codec X] [Codec Y] (f : X → Y) :=
  RegisterWitness.Easy R f

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyIterate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time iteration of a fixed linear command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {X : Type} [Codec X] {R : ℕ}

noncomputable def copies (c : Cmd) : ℕ → Cmd
  | 0 => .pass
  | n+1 => (copies c n).join c

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveTranspose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated fixed commands for gathering and scattering a row bank

The input arity determines how often to prepend a row to the per-address
tuples. The output arity determines how often to split off one row. Both
iterations use a fixed state type, including at arity zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveTranspose

open IntegerMultiplication IntegerMultiplication.Code MixBankLayout

variable {X : Type} [Codec X] (d : X)

open _root_.OAI.Computability.NearSquareRoot.MixBankLayout (tail_easy)

noncomputable def gatherInit (p : Tally × Bank X) : Bank X × Bank X :=
  (p.2.reverse,p.1.map fun _ => [])

noncomputable def collect (n : ℕ) (p : Tally × Bank X) : Bank X := ((gatherStep d)^[n] (gatherInit p)).2

open KernelEffectiveFamily Filter

end KernelEffectiveTranspose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective transpose on Walsh record banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code MixBankLayout

noncomputable abbrev Record := Dusk.Pair
noncomputable abbrev Bank := List (List Record)
noncomputable abbrev Rulers := Tally × Tally

noncomputable abbrev blank : Record := ([],[])

noncomputable abbrev gatherInit := KernelEffectiveTranspose.gatherInit (X := Record)
noncomputable abbrev gatherStep := KernelEffectiveTranspose.gatherStep blank
noncomputable abbrev collect := KernelEffectiveTranspose.collect blank
noncomputable abbrev scatterInit := KernelEffectiveTranspose.scatterInit (X := Record)
noncomputable abbrev scatterStep := KernelEffectiveTranspose.scatterStep blank
noncomputable abbrev scatterDone := KernelEffectiveTranspose.scatterDone (X := Record)
noncomputable abbrev distribute := KernelEffectiveTranspose.distribute blank

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packet interface to the effective fixed-coefficient mixer

The two arithmetic rulers are selected from a fixed control header. The
complete header is available again on return, including any recursion
descriptor or shape rulers parked by the caller.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code KernelPassMix MixBankLayout

variable {H : Type} [Codec H]
noncomputable abbrev RowFunction := Tally × List Record → List Record

noncomputable def replicated (key : H → Rulers) (z : H × Bank) : H × (List Tally × Bank) :=
  (z.1,List.replicate (key z.1).1.length (key z.1).2,z.2)

noncomputable def finish (i o : ℕ) (f : RowFunction) (z : List Tally × Bank) : Bank :=
  distribute o ((zipFair [] [] (z.1,collect i (ruler z.1,z.2))).map f)

noncomputable def answer (key : H → Rulers) (i o : ℕ) (f : RowFunction) (z : H × Bank) : H × Bank :=
  (z.1, finish i o f (replicated key z).2)

noncomputable def expense (key : H → Rulers) (z : H × Bank) : ℕ :=
  size z + ((key z.1).1.length+1)*size (key z.1).2

open _root_.OAI.Computability.NearSquareRoot.KernelPassMixBanks (finish_eq)
open _root_.OAI.Computability.NearSquareRoot.KernelPassMixBanks (size_replicate)

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a child descriptor with literal arity, batch and axis inputs

One polynomial descriptor command reads its three parameters from the tape.
The input carries the active bit count in unary, bounding the smaller child
bit count that will be used as the exponent in the spectator lengths.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode

noncomputable abbrev Params := Tally × Tally × Tally

noncomputable def params (A W j : ℕ) : Params := (tally A,tally W,tally j)

structure World where
  a : ℕ
  W : ℕ
  axis : Fin (a+1)
  shape : Shape

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildAdapterSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Stream := List Dusk.Pair

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Prepare the recursive packet, call the scoped program on its left field
while the parent frame is parked, and restore the parent layout. -/
noncomputable def command (down : Control → Cmd) (up : Cmd) (k : Control) : Cmd :=
  (down k).join ((PhysicalWalshCompile.left (.again 0)).join up)

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total computability of the physical template's exact P192 program file

The numeric assembly carries every compiler site, including its enclosing
recursion scope. Its result is the file of the physical command itself.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code KernelPass.ComputableSyntax GeneratorSyntax

noncomputable def leftFile (v : File) : File := lookFile 0
  (Prog.options.map fun a : Option Ltr => joinFile (file ltr (.pop 0))
    (match a with | some .node => joinFile v (file ltr (pack 0)) | _ => file ltr .pass))

noncomputable def parallelFile (b : BankCode) (i : ℕ) (p q : File) : File :=
  joinFile (joinFile (joinFile (file ltr (b.split i)) (leftFile p)) (file ltr b.swap))
    (joinFile (leftFile q) (file ltr b.finish))

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective compilation of tagged scalar actions

The dispatch consumes the unary tag on register zero. Each table entry
contributes a pair of inspections to the finite control, and an out-of-range
tag selects the supplied default action.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveSelect
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily
open RegisterWitness (splitRoot_within)

noncomputable def split (atom node : Cmd) := splitRoot 0 (fun _ => atom) node

noncomputable def splitFile (atom node : File) : File :=
  lookFile 0 (Prog.options.map fun top : Option Ltr => joinFile (file ltr (.pop 0))
    (match top with
    | some (.bit _) => atom
    | some .node => node
    | _ => file ltr .pass))

noncomputable def chooseCmd {P : Type} (action : P → Cmd) (default : P) : List P → Cmd
  | [] => .join (discard 0) (action default)
  | p::ps => split (action p) (split (chooseCmd action default ps) .pass)

end EffectiveSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectSpectator
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tag-independent transport commands for the scale bank

Expanding spectator positions and zipping scalar tags with records operate on
whole encoded trees. Their register bound is independent of the number of tags.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code Filter RegisterWitness KernelScaleSpectator

noncomputable abbrev SpectatorInput := ℕ+ × ℕ+ × List Tree

end RegisterSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterDivide
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact division of a tally by a hardcoded arity -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterDivide
open IntegerMultiplication Code CommonRegisters RegisterWitness

/-- Consume exactly a block of list cells. A short block gives the empty tally. -/
noncomputable def block : ℕ → Cmd → Cmd
  | 0, k => k
  | j+1, k => splitRoot 0 (fun _ => give 0 false)
      (splitRoot 0 (fun _ => block j k) .pass)

noncomputable def emit : Cmd := .join (.again 0) (.join (give 0 false) (pack 0))

noncomputable def command (d : ℕ) : Cmd := .tie (block (d+1) emit)

end RegisterDivide

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveContext
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterated finite syntax contexts in the address-alignment compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterAlign
open IntegerMultiplication Code GeneratorSyntax

/-- Substituting a command in a finite template. The three alternatives of
`inspect` are the two bit leaves and the pair constructor. -/
inductive Template
  | hole
  | fixed (c : Cmd)
  | join (f g : Template)
  | inspect (i : ℕ) (zero one fork : Template)

namespace Template

noncomputable def subst (c : Cmd) : Template → Cmd
  | .hole => c
  | .fixed d => d
  | .join f g => (subst c f).join (subst c g)
  | .inspect i f g h => splitRoot i (fun b => if b then subst c g else subst c f) (subst c h)

noncomputable def substituteFile (s : File) : Template → File
  | .hole => s
  | .fixed d => file ltr d
  | .join f g => joinFile (substituteFile s f) (substituteFile s g)
  | .inspect i f g h => lookFile i (Prog.options.map fun x : Option Ltr =>
      joinFile (file ltr (.pop i)) (match x with
        | some (.bit false) => substituteFile s f
        | some (.bit true) => substituteFile s g
        | some .node => substituteFile s h
        | _ => file ltr .pass))

noncomputable def iterate (t : Template) (base : Cmd) : ℕ → Cmd
  | 0 => base
  | n+1 => subst (iterate t base n) t

/-- Wrapping the hole in a right-component call uses registers zero through two. -/
noncomputable def right : Template :=
  .inspect 0 (.fixed .pass) (.fixed .pass)
    (.join (.fixed (move 0 1 2)) (.join .hole (.fixed ((move 1 0 2).join (pack 0)))))

end Template

end RegisterAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def cost : List (Tree × Tree) → ℕ
  | [] => 1
  | (u,v)::t => 50*(u.count+v.count+1)+cost t

noncomputable def result : List (Tree × Tree) → Tree → Tree
  | [], x => x
  | (u,v)::t, x => if u=x then v else result t x

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedArithmetic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic on the column and parity registers of a scale pass

A physical column holds one bit per slot. Two consecutive columns select a
base-four address in the mask table. Each bit in the selected mask toggles
the corresponding parity register. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded

open KernelSelectorAlign (Column get ofFn)
open KernelComputableAddress

/-- Interleave the low and high bits of each slot to form one base-four digit. -/
noncomputable def pairedRank (a u x : ℕ) : ℕ :=
  assemble 4 (a+1) fun i => digit 2 u i + 2 * digit 2 x i

/-- Add a selected mask to the current binary signature coordinatewise modulo two. -/
noncomputable def updateParity (q maskVal acc : ℕ) : ℕ :=
  assemble 2 q fun j => (digit 2 acc j + digit 2 maskVal j) % 2

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCoded
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The numeric finite transition table for the scale selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded
open IntegerMultiplication Code KernelComputableAddress
open KernelSelectorAlign (Column)

noncomputable def tickRank (p : P) (v n : ℕ) : ℕ :=
  let acc := n % modulus p
  let ph := n / modulus p
  if ph = 0 then acc+(v+1)*modulus p
  else updateParity p.2.1 (p.2.2.getD (pairedRank p.1 (ph-1) v) 0) acc

noncomputable def finishTable (p : P) := (List.range (stateCount p)).map fun n =>
  (send (tally n),send (tally (n % modulus p)))

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal truth tables for an interchange bank instruction

The bank order, alphabet and table operation are inputs to the compiler. An
entry is a pair of raw P192 forests in the specified input and output orders.
The code reads the same literal table that is generated by enumerating all
input tuples. This includes nullary tables and empty output banks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- The output column of the truth table is calculated from its input word. -/
noncomputable def literal {A : Type*} (alphabet : List A) (arity : ℕ) (enc : A → Tree)
    (result : List A → Tree) : List (Tree × Tree) :=
  (words alphabet arity).map fun w => (Task.forest enc w,result w)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedSpell
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal spellings of the scale-pass registers

A nested column places a fork marker before each bit except its final bit.
The parity register and the saved column rank use unary rulers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded

open IntegerMultiplication.Code
open GeneratorSyntax (ltr)
open KernelSelectorAlign (Column get)
open KernelComputableAddress

/-- Spelling of a nested column directly from its binary rank. -/
noncomputable def columnWord (a k : ℕ) : List ℕ := fromDigits a (digit 2 k)

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def spanOf (o : Op) (h : UnitFields b o) : Span b :=
  ⟨negative o, ⟨numerator o, h.1, h.2.1⟩, ⟨denominator o, h.2.2.1, h.2.2.2⟩⟩

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairApply
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_outside _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_slot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary-coordinate execution of a ground-ring repair table

The pencil reads the original records and a singly swapped copy for each
field. Only the two blocks of check rows undergo the spectral conversion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair

open Matrix NearSquareRoot.SwapSpectrum
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (swapFold)

variable {R I J : Type} [CommRing R] {m : ℕ} {C : Type*}
noncomputable abbrev Stream (m : ℕ) (C R : Type*) := Row (Fin m) C R

/-- Apply a ground-ring matrix independently at each address. -/
noncomputable def mix {U V : Type} [Fintype U] (M : Matrix V U R) (x : U → Stream m C R) : V → Stream m C R :=
  fun i => ∑ j, M i j • x j

/-- One ordinary pencil stage consists of a constant mixer and one singly
swapped mixer per field. -/
noncomputable def pencil [Fintype I] (t : Spec R I J m) (x : I → Stream m C R) : I → Stream m C R :=
  mix t.base x + ∑ j, mix (t.term j) (fun i => swapRow j (x i))

variable [LinearOrder C]

noncomputable def addressSign (a : Address (Fin m) C) (j : Fin m) : Bool := decide ((a j).2 < (a j).1)

noncomputable abbrev changeBasis (half : R) (hh : 2 * half = 1) :=
  spectrum (C := C) (List.finRange m) half hh

/-- A linear projection of each row onto one spectral coordinate. -/
noncomputable def observe {U : Type} (half : R) (hh : 2 * half = 1) (a : Address (Fin m) C) :
    (U → Stream m C R) →ₗ[R] (U → R) where
  toFun x i := changeBasis half hh (x i) a
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

variable [Fintype I]

variable [DecidableEq I]

variable [Fintype J]

/-- Apply the two input blocks of one table output in spectral coordinates
and return the resulting check rows to ordinary coordinates. -/
noncomputable def correction (t : Spec R I J m) (half : R) (hh : 2 * half = 1) (out : Bool)
    (x y : J → Stream m C R) : J → Stream m C R :=
  fun i => (changeBasis half hh).symm fun a =>
    (t.correct (addressSign a) out false *ᵥ observe half hh a x +
      t.correct (addressSign a) out true *ᵥ observe half hh a y) i

/-- Ordinary-coordinate repair using four predictor evaluations, two check
mixers and the two correction output blocks. -/
noncomputable def run (t : Spec R I J m) (order : ℕ) (half : R) (hh : 2 * half = 1)
    (x : I → Stream m C R) : I → Stream m C R :=
  let P := (pencil t)^[order]
  let px := P x
  let a := mix t.extract px
  let b := mix t.extract x
  let v := correction t half hh false a b
  let w := correction t half hh true a b
  px - half • (P (P px) - px) - P (mix t.restore v) + mix t.restore w

end InterchangeROMRepair

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling pivot descriptors from finite positional data

All radices, field positions and parent dimensions are inputs of the same
polynomial header program. A finite sequence of pivots changes only the
literal installed ahead of this program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeBatch

noncomputable abbrev Cuts := Tally × Tally × Tally × Tally
noncomputable abbrev Spec := Tally × List Cuts

noncomputable def metadata (b : ℕ) {J : Type} {n : ℕ} (ord : J ≃ Fin n) (pairs : List (J × J)) : Spec :=
  (tally b,pairs.map fun xy => (tally (ord xy.1).val, tally (n-(ord xy.1).val-1),
    tally (ord xy.2).val,tally (n-(ord xy.2).val-1)))

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressCommand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single pivot descriptor kernel and its recursive command

The literal carrying the radix and the cuts varies with the finite template.
The register cutoff, the descriptor kernel and the exponents in its clock
are common to all templates. Neither the descriptor kernel nor the call loop
duplicates the live payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims NearSquareRoot.InterchangeBatch Space
  CommonRegisters RegisterWitness InterchangeSpace
open Filter

/-- Install the template literal on the header side of the caller's packet. -/
noncomputable def prepare (core : Cmd) (s : Spec) : Cmd :=
  splitRoot 0 (fun _ => .pass)
    (((Task.prepare 0 (send s)).join ((pack 0).join core)).join (pack 0))

/-- The enclosing recursive routine lies one binder outside the batch loop. -/
noncomputable def command (core : Cmd) (s : Spec) : Cmd :=
  (prepare core s).join (batch (.again 1))

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMColors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Loom.instFiniteStateBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing one color class by its Boolean masks

One fixed command selects the payloads marked in source order and places them
in the marked destination slots. Source and destination masks are ordinary input
streams, independent of the radix and the address transformation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMColors

open IntegerMultiplication.Code Space

noncomputable abbrev Data := List Tree × List Bool × List Bool

noncomputable def sourcePairs (d : Data) :=
  (cutLists (ruler d.2.1, zipSafe false (.atom false) (d.2.1, d.1))).1

/-- The class stream at destination positions, with at most one payload per slot. -/
noncomputable def pass (d : Data) : List (List Tree) :=
  Ribbon.dress true (d.2.2, Ribbon.read true (sourcePairs d))

theorem pass_easy : Easy pass := by
  have masks : Easy (fun d : Data => d.2.1) := by fun_prop
  have source : Easy (fun d : Data => d.1) := Easy.fst
  have pairs : Easy sourcePairs :=
    (easy_cut ((Easy.ruler masks).pair (easy_zipSafe false (Tree.atom false) (masks.pair source)))).fstCompose
  exact ((show Easy (fun d : Data => d.2.2) by fun_prop).pair
    (Ribbon.easyRead true pairs)).compose (Ribbon.easyDress true)

theorem sourcePairs_map (s : List (Bool × Tree)) (mask : List Bool) :
    sourcePairs (s.map Prod.snd, s.map Prod.fst, mask) = s := by
  have prefixEq (r : List (Bool × Tree)) (a : List Bool) (b : List Tree) :
      ((r.map Prod.fst ++ a).zip (r.map Prod.snd ++ b)).take r.length = r := by
    induction r with
    | nil => simp
    | cons x r ih => simpa [List.zip] using congrArg (List.cons x) ih
  simpa only [sourcePairs, cutLists, ruler_length, zipSafe, List.length_map] using
    prefixEq s (List.replicate s.length false) (List.replicate s.length (.atom false))

/-- Equal class subsequences express the within-class order condition used in
the affine address permutation. -/
theorem pass_eq {s d : List (Bool × Tree)} (agree : Ribbon.read true s = Ribbon.read true d) :
    pass (s.map Prod.snd, s.map Prod.fst, d.map Prod.fst) = d.map (Ribbon.keep true) := by
  rw [pass, sourcePairs_map, agree, Ribbon.frame]

end InterchangeROMColors

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMColorBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical command for all finite color partitions

The routing input consists of Boolean source/destination mask pairs followed by
one copy of the source payload stream. The natural class numbers and the
expected destination occur only in the specification.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMColors

open IntegerMultiplication.Code Space

noncomputable abbrev StepInput := (List Bool × List Bool) × (List Tree × List (List Tree))
noncomputable def step (i : StepInput) :=
  (i.2.1, Ribbon.unite (pass (i.2.1, i.1), i.2.2))

theorem easy_step : Easy step := by
  have payload : Easy (fun i : StepInput => i.2.1) := by fun_prop
  exact payload.pair (Ribbon.easyUnite ((((payload.pair Easy.fst).compose pass_easy).pair
    (by fun_prop : Easy (fun i : StepInput => i.2.2)))))

noncomputable def seed (v : List Tree) := (v, v.map fun _ => ([] : List Tree))

end InterchangeROMColors

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Header := Tally × Tally × Tally × Tally × Tally
noncomputable abbrev MaskQuery := Header × Tally × Tally

noncomputable def rankPairs (d : Tally) := (Iter.lineup d).flatMap fun u =>
  (Iter.lineup d).map fun v => (u,v)

noncomputable def both (r : (Tally × Tally) × Header) : MaskQuery × MaskQuery :=
  ((r.2,r.1.1,r.1.2),(r.2,r.1.2,r.1.1))

end InterchangeROMLeafMasksBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksShape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Header := Tally × Tally × List Tally × List Tally × List Tally

end InterchangeROMLeafMasksShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksSingle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One variable leaf class in native rectangular row order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasks

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Bits IntegerMultiplication.Carry

noncomputable abbrev Head := Tally × Tally × Tally × Tally × Tally
noncomputable abbrev Query := Head × Tally × Tally

noncomputable def head (p d g s : ℕ) : Head :=
  (tally p,tally d,tally g,tally s,tally (g*(d*s)))

noncomputable def query (p d g s u v : ℕ) : Query := (head p d g s, tally u, tally v)

noncomputable def early (q : Query) := (born q.2.1.length,born q.1.2.1.length,born q.1.2.2.2.2.length)
noncomputable def late (q : Query) := (born q.2.2.length,born q.1.2.1.length,born q.1.2.2.2.1.length)

variable {I : Type} {P H G B : I → Type} (p : (i : I) → Series (P i))
    (h : (i : I) → Series (H i)) (g : (i : I) → Series (G i)) (b : (i : I) → Series (B i))
    (pp : ∀ i, 0 < (p i).count) (ph : ∀ i, 0 < (h i).count)
    (pg : ∀ i, 0 < (g i).count) (pb : ∀ i, 0 < (b i).count)
    (u v : (i : I) → Fin (h i).count)

noncomputable abbrev rows (i : I) := (p i).cart ((h i).cart ((g i).cart ((h i).cart (b i))))

end InterchangeROMLeafMasks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorThreshold
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thresholds for the interior three-field XOR

A single active field on each side of the three native fields pays for
the polynomial table reserve and the sublinear row-interpreter factor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorThreshold

open IntegerMultiplication IntegerMultiplication.Strip NearSquareRoot.Controlled
open XorReserve

noncomputable def cutoff (D Q : ℕ) := max 6 (payloadBits D Q)

/-- Exact clock emitted by the bounded gate interpreter. -/
noncomputable def gateClock (ρ : ℝ) (L V : ℕ) :=
  (4+3*guardWidth (3*L))*(V*(factor ρ L+1))+1

end PhysicalWalsh.XorThreshold

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def volumeTerm (ρ : ℝ) (n : ℕ) := (capacity n : ℝ)*addressBits n*(1+(addressBits n:ℝ))^ρ

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging actual permutation records and total row profiles to the input width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open Filter IntegerMultiplication FixedCandidate DigitPacking FixedLayer

/-- Number of data slots in the native row allowance for a complete complex grid array. -/
noncomputable def gridVolume (n : ℕ) := 2^(addressBits n)*(384*addressBits n+23)

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetNativeTick
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full native batch charge for the position program and the table-selected mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open DigitPacking Controlled.PositionProgram

noncomputable def nativeTick (ρ : ℝ) (n : ℕ) :=
  gridVolume n * (positionFactor ρ (addressBits n) + rowFactor (addressBits n) ρ + 1) + n

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-register builder for varying finite P192 series

Register one holds a single reusable copy of the source. The program visits
the selected fields in reverse order and accumulates their forest on register
zero. Scratch storage is reused after each field; only the final result,
source and largest single-field allowance enter its space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

variable {K : Type}

noncomputable def appendForest (q : K → Tree) (l : List K) (past : Tree) : Tree :=
  l.foldl (fun tail k => .fork (q k) tail) past

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the numbered source rows of an interchange route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters

variable {M : Type}

/-- The output contains the common header followed by the newly routed rows. -/
noncomputable def packet (header : Tree) (xs : List Tree) := Tree.fork header (Task.forest id xs)

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

noncomputable def source (xs : List Tree) (j : ℕ) : Tree := xs[j]?.getD (.atom false)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMEffectiveCell
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable source-row selection and compilation of a literal movement bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code LoomRegisters GeneratorSyntax

variable {X M K : Type} [Primcodable X] [Primcodable M] [Primcodable K]

/-- Quoting the branch of a tree parser requires only the file for its node case. -/
noncomputable def nodeFile (c : File) : File :=
  lookFile 0 (Prog.options.map fun a : Option Ltr =>
    joinFile (file ltr (.pop 0)) (if a = some .node then c else file ltr .pass))

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective generation of variable pivot code

The compiler enumerates the serialized control file of a pivot batch from the
radix, number of slots and ordinary list of pairs of natural ranks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax

variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]

noncomputable def numericSpec (radix n : ℕ) (pairs : List (ℕ × ℕ)) : Spec :=
  (tally radix,pairs.map fun ⟨x,y⟩ => (tally x,tally (n-x-1),tally y,tally (n-y-1)))

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirror
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform reversal of one contiguous field in a packed stream

The command accepts three dimension lists and the flat payload. It computes
two sets of cuts, splits first by suffix and then by prefix, reverses each
list of field values, and flattens the result.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom IntegerMultiplication.Adic
  NearSquareRoot.Space

noncomputable abbrev Dims3 := List Tally × List Tally × List Tally

structure Instance where
  before : Tape
  axis : Tape
  after_ : Tape
  hbefore : solid before
  haxis : solid axis
  hafter : solid after_
  rows : List (List (List Tree))
  outer : rows.length = room before
  middle : ∀ x ∈ rows, x.length = room axis
  inner : ∀ x ∈ rows.flatten, x.length = room after_

namespace Instance
noncomputable def dims (x : Instance) : Dims3 := (shape x.before,shape x.axis,shape x.after_)
noncomputable def flat (x : Instance) := x.rows.flatten.flatten
noncomputable def query (x : Instance) := Tree.fork (send x.dims) (send x.flat)
noncomputable def answer (x : Instance) := send ((x.rows.map List.reverse).flatten.flatten)
noncomputable def cells (x : Instance) := room x.before * room x.axis * room x.after_
noncomputable def work (x : Instance) := x.query.count + x.cells
end Instance

theorem send_count {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl

noncomputable def cuts (m n : ℕ) := List.replicate m (tally n)

theorem cuts_size (m n : ℕ) : size (cuts m n) = m * (2*n+2) + 1 := by
  induction m with
  | zero => simp [cuts]
  | succ m ih =>
    change size (tally n :: cuts m n) = _
    rw [size_cons,size_tally,tally_length,ih]
    ring

noncomputable abbrev SolidPair := {s : Tape // solid s} × {s : Tape // solid s}

theorem cut_program :
    Task (fun s : SolidPair => room s.1.val * room s.2.val)
      (fun s => send (shape s.1.val,shape s.2.val))
      (fun s => send (cuts (room s.1.val) (room s.2.val))) := by
  let v := fun s : SolidPair => (tally (room s.1.val),tally (room s.2.val))
  have first := (unary.on (Prod.fst : SolidPair → _)).left (fun s => send (shape s.2.val))
  have second := (unary.on (Prod.snd : SolidPair → _)).right (fun s => send (tally (room s.1.val)))
  have rep := generate.on v
  have make := (first.compose second).compose rep
  refine (make.conform (fun _ => rfl) (fun _ => rfl) (fun s => by simp [v,cuts])).bound 13 ?_
  intro s
  have hp := wide _ s.1.property
  have hq := wide _ s.2.property
  have a := Nat.le_mul_of_pos_left (room s.2.val) hp
  have b := Nat.le_mul_of_pos_right (room s.1.val) hq
  change (room s.1.val + ((send (tally (room s.1.val))).count + room s.2.val)) +
    ((tally (room s.1.val)).length+1)*size (tally (room s.2.val)) + 1 ≤ _
  simp only [send_count, size_tally,tally_length,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  rw [Nat.mul_left_comm]
  omega

noncomputable def allCuts (x : Instance) :=
  (cuts (room x.before * room x.axis) (room x.after_), cuts (room x.before) (room x.axis))

noncomputable def route (u : (List Tally × List Tally) × List Tree) :=
  let inner := (Piecework.segment u.1.1 u.2).1
  let middle := (Piecework.segment u.1.2 inner).1
  (middle.map List.reverse).flatten.flatten

theorem route_easy : Easy route := by unfold route; fun_prop

theorem number_rows (x : Instance) :
    x.rows.flatten.length = room x.before * room x.axis := by
  rw [List.length_flatten]
  rw [show x.rows.map List.length = List.replicate (room x.before) (room x.axis) from
    (List.map_congr_left x.middle).trans (by simp [x.outer])]
  simp

theorem route_eq (x : Instance) :
    route (allCuts x,x.flat) = (x.rows.map List.reverse).flatten.flatten := by
  have h₁ := Piecework.prescribed x.rows.flatten
  rw [many _ _ _ (number_rows x) x.inner] at h₁
  have h₂ := Piecework.prescribed x.rows
  rw [many _ _ _ x.outer x.middle] at h₂
  simp [route, allCuts, Instance.flat, cuts, h₁, h₂]

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirrorNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical field reversal implements the signed affine mirror -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.Space

variable {A : Type} {p f : ℕ} [NeZero p] {P S : Tape} {s : Series A}

noncomputable def nestedRows (P : Tape) (p f : ℕ) (S : Tape)
    (v : Pin P × Block p f × Pin S → Tree) :=
  (layout P).tab (fun z => (line p f).tab (fun i => (layout S).tab (fun w => v (z,i,w))))

omit [NeZero p] in
theorem field_solid (hp : 2 ≤ p) : solid (field p f) := by
  induction f with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ f ih => exact (solid_cons ..).mpr ⟨hp,ih⟩

/-- Realize the current flat stream as a rectangular list of suffix blocks. -/
noncomputable def native (e : Slot s P (line p f) S) (hp : 2 ≤ p) (hP : solid P) (hS : solid S)
    (v : A → Tree) : Instance where
  before := P
  axis := field p f
  after_ := S
  hbefore := hP
  haxis := field_solid hp
  hafter := hS
  rows := nestedRows P p f S (v ∘ e.view.cast.symm)
  outer := by simp only [nestedRows,Series.card,space]
  middle x h := by
    obtain ⟨z,rfl⟩ := (Series.elements ..).mp h
    exact (Series.card ..).trans (space _)
  inner x h := by
    obtain ⟨row,hrow,hx⟩ := List.mem_flatten.mp h
    obtain ⟨z,rfl⟩ := (Series.elements ..).mp hrow
    obtain ⟨i,rfl⟩ := (Series.elements ..).mp hx
    exact (Series.card ..).trans (space _)

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common blank for independently coded tape banks

A distinguished symbol `none` represents the local blank on each bank. Reading
and writing use the tape index in finite control. This coding preserves every
head position and every halting time, and sends loaded or completed tapes to
the literal representation with the same single blank on every tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.CommonBlank

open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq A]

noncomputable def tape (b : A) (x : Tape A) : Tape (Option A) := ⟨x.pos, encode b ∘ x.view⟩

noncomputable def config (b : I → A) (x : Config A Q I) : Config (Option A) Q I :=
  ⟨x.pc,fun i => tape (b i) (x.tape i)⟩

end Uniform.CommonBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ROM encoding for the fixed interpreter

Each finite-control candidate contributes one row per control state. A row stores
a literal branch per possible read tuple, followed by the unary destination for a
moving transition. The list of read tuples is supplied explicitly, so the encoder
computes from an effectively enumerated alphabet and fixed tape set.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type} {m : ℕ}

/-- Both interpreter program tapes carry this same list. -/
noncomputable def program (machine : TM.Rule A (Fin m) I) (reads : List (I → A)) : List (Tag A I) :=
  .origin :: ((List.finRange m).flatMap (rowCode machine reads) ++ [.endCode])

/-- The tail after the entire current row, including the terminal marker. -/
noncomputable def afterRow (machine : TM.Rule A (Fin m) I) (reads : List (I → A)) (q : Fin m) :=
  ((List.finRange m).drop (q.val+1)).flatMap (rowCode machine reads) ++ [.endCode]

noncomputable def isBranchOf (read : I → A) (t : Tag A I) : Prop :=
  ∃ op, t = .branch read op

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoad
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical storage for the interpreter's ROM

All tapes use the same blank. On a program tape a data-side blank decodes as an
end-code marker. Normalization preserves the entire transition sequence, the physical
head positions, and the contents of every data tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type}

/-- The data alphabet remains unchanged on data tapes. On ROM tapes all
data-side cells are read exactly as an end-of-code tag. -/
noncomputable def normalizeLetter (i : Index I) (c : Letter A I) : Letter A I :=
  match i, c with
  | .inr _, .inl _ => .inr .endCode
  | _, c => c

noncomputable def normalizeTape (i : Index I) (t : TM.Tape (Letter A I)) : TM.Tape (Letter A I) :=
  ⟨t.pos,fun k => normalizeLetter i (t.view k)⟩

noncomputable def normalize (c : TM.Config (Letter A I) PC (Index I)) :
    TM.Config (Letter A I) PC (Index I) :=
  ⟨c.pc,fun i => normalizeTape i (c.tape i)⟩

noncomputable def normHeads (v : Index I → Letter A I) (i : Index I) :=
  normalizeLetter i (v i)

noncomputable def normCommand (op : PC × (Index I → Letter A I × TM.Move)) :
    PC × (Index I → Letter A I × TM.Move) :=
  (op.1,fun i => (normalizeLetter i (op.2 i).1, (op.2 i).2))

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversalRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulation on the common tape family

The transition function `rule blank`, its state set and its two extra heads are
the same for every encoded finite control. The length of the finite ROM bounds
the number of physical transitions per candidate step, including the row search,
destination scan, and rewind.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication
variable {A I : Type} [Finite A] [Finite I] {m : ℕ}
variable (blank : A) (machine : TM.Rule A (Fin m) I) (rs : List (I → A))
variable (complete : ∀ r, r ∈ rs)

/-- Boundary of an interpreted step, with one ROM head on the current row. -/
noncomputable def ready (b : Bool) (c : TM.Config A (Fin m) I) :=
  conf (fetch (program machine rs)) c.tape b .seek (rowAddress machine rs c.pc) 0

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoadSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space of a finite ROM interpretation

A fixed program of length `L` takes at most `K=4(L+1)` physical transitions
between simulated boundaries. Only the selected transition moves data heads, so
the exact original data cover suffices. Both ROM heads lie between zero and `L`
at boundaries. Expanding this interval by `K` covers each ROM head throughout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication
variable {A I : Type} {m : ℕ}

/-- A set of tape-address pairs covering every prefix of an exact duration. -/
noncomputable def covered {A Q I : Type} (machine : TM.Rule A Q I) (x : TM.Config A Q I)
    (t : ℕ) (cells : Finset (I × ℤ)) :=
  ∀ k ≤ t, ∀ z, Trace (TM.advance machine) x k z → ∀ i, (i,(z.tape i).pos) ∈ cells

noncomputable def enlarged (C : Finset (I × ℤ)) (L K : ℕ) :
    Finset (Index I × ℤ) := by
  classical
  let data := C.image (fun p : I × ℤ => ((Sum.inl p.1 : Index I),p.2))
  let rom := (Finset.univ (α := Bool) ×ˢ Finset.Icc (-(K : ℤ)) (L + K : ℤ)).image
    (fun p : Bool × ℤ => ((Sum.inr p.1 : Index I),p.2))
  exact data ∪ rom

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Duplicating the generated interpreter table

Both ROM heads start at cell zero. The loader copies all tags simultaneously to the
second tape, recognizes the first data-side blank, and rewinds to the origin tag.
On return the source head advances to the first row, and the duplicate stays at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal.Loader

open IntegerMultiplication TM
variable {A I : Type}

noncomputable instance instFiniteControl : Finite Control := Finite.of_injective
  (fun q : Control => match q with | .copy => (0 : Fin 3) | .rewind => 1 | .done => 2)
  (by intro x y h; cases x <;> cases y <;> simp_all)

/-- The same three states load every finite program table. -/
noncomputable def rule : Rule (Letter A I) Control (Index I)
  | .copy, v =>
    match v (.inr false) with
    | .inr tag => issue v .copy .right .right (.inr tag)
    | .inl _ => issue v .rewind .stay .stay (v (.inr true))
  | .rewind, v =>
    match v (.inr false) with
    | .inr .origin => issue v .done .right .stay (v (.inr true))
    | _ => issue v .rewind .left .left (v (.inr true))
  | .done, _ => none

noncomputable def absoluteWord (blank : A) (code : List (Tag A I)) : ℤ → Letter A I :=
  (Tape.loaded (.inl blank) (code.map Sum.inr)).view

noncomputable def atPos {X : Type} (f : ℤ → X) (p : ℤ) : Tape X := ⟨p, fun k => f (p+k)⟩

noncomputable def copied (blank : A) (code : List (Tag A I)) (k : ℕ) : ℤ → Letter A I :=
  fun z => if z < k then absoluteWord blank code z else .inl blank

noncomputable def forward (blank : A) (code : List (Tag A I)) (d : I → Tape A) (k : ℕ) :=
  state .copy d (romWord blank code k) (atPos (copied blank code k) k)

noncomputable def backward (blank : A) (code : List (Tag A I)) (d : I → Tape A) (k : ℕ) :=
  state .rewind d (romWord blank code k) (romWord blank code k)

/-- Single generated table on the source, entirely blank second program tape. -/
noncomputable def initial (blank : A) (code : List (Tag A I)) (d : I → Tape A) :=
  state .copy d (romWord blank code 0) (romWord blank [] 0)


/-- On data tapes the fence consists of the original head cell. On each
ROM tape it includes displacements from zero through the first blank. -/
noncomputable def bound (d : I → Tape A) (romBound : ℕ) : Index I → ℤ
  | .inl i => (d i).pos
  | .inr _ => romBound

noncomputable def safe (d : I → Tape A) (l : ℕ) (x : Config (Letter A I) Control (Index I)) :=
  ∀ i, bound d 0 i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ bound d l i


/-- The control that loads one generated table and immediately interprets it. -/
noncomputable def installAndRun [Finite A] [Finite I] (blank : A) :
    Rule (Letter A I) (Control ⊕ PC) (Index I) :=
  TapeSequence.rule rule (Universal.rule blank) (false,.seek)

end Universal.Loader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramReindexRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing a generated transition table with arbitrary finite control -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal.Reindex

open IntegerMultiplication TM
variable {A Q I : Type} [Finite A] [Fintype I] {m : ℕ}

/-- Construct the finite table in row order from a given state enumeration. -/
noncomputable def encode (enum : Q ≃ Fin m) (q : Q) (candidate : Rule A Q I) (reads : List (I → A)) :=
  program (rule (numbering enum q) candidate) reads

end Universal.Reindex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROM
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def config (q : Control M) (f : ℤ → D) (p : ℤ) (blank : D) (xs : List D) (u : ℤ) :
    Config D (Control M) Bool :=
  ⟨q,fun i => if i then Reset.atHead u (contents blank xs) else Reset.atHead p f⟩

end GeneratorROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def source (blank : A) : Option Γ' → Letter A I
  | none => .inl blank
  | some .bit0 => .inr .tick
  | some .bit1 => .inr .row
  | some .cons => .inr .endCode
  | some .consₗ => .inr .origin

noncomputable def token : Letter A I → Option Γ'
  | .inr .tick => some .bit0
  | .inr .row => some .bit1
  | .inr .endCode => some .cons
  | .inr .origin => some .consₗ
  | _ => none

@[simp] theorem token_source (blank : A) (x : Option Γ') : token (source (I := I) blank x) = x := by
  cases x with
  | none => rfl
  | some g => cases g <;> rfl

noncomputable def mapTape {B D : Type} (f : B → D) (T : Tape B) : Tape D := ⟨T.pos,fun i => f (T.view i)⟩

noncomputable def mapConfig {B D Q J : Type} (f : B → D) (c : Config B Q J) : Config D Q J :=
  ⟨c.pc, mapTape f ∘ c.tape⟩

noncomputable def alphabetRule {B D Q J : Type} (f : B → D) (g : D → B) (r : Rule B Q J) :
    Rule D Q J := fun q h =>
  (r q (g ∘ h)).map fun (v,op) => (v,fun i => (f (op i).1,(op i).2))

noncomputable abbrev Control (c : Code) (m : ℕ) := (GenControl c ⊕ GeneratorROM.Control m) ⊕ (Loader.Control ⊕ PC)

noncomputable section
open scoped Classical

noncomputable def symbolWord (enum : Tag A I ≃ Fin (M+1)) (v : List (Tag A I)) :=
  v.map (fun x => (enum x).val)

noncomputable def sourceTape (blank : A) (w out : List ℕ) :=
  mapTape (source (I := I) blank) (Generator.generated w out .main)

noncomputable def parseTime (enum : Tag A I ≃ Fin (M+1)) (v : List (Tag A I)) :=
  (trList (symbolWord enum v)).length + v.length + 2

end
end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {D : Type}

variable (blank mark cons one : D) (H : ℤ) (j : ℕ)
noncomputable abbrev src (q : ℤ) := atOffset H q (source blank mark H j).view
noncomputable abbrev dst (q : ℤ) (k : ℕ) := atOffset 0 q (partialWord blank (word cons one j) k)
noncomputable abbrev endDst (q : ℤ) := atOffset 0 q (Tape.loaded blank (word cons one j)).view

end Generator.Input

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInputRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Starting the generator and interpreter from an ordinary unary tape

The extra tape holds the scheduler's unary index at an arbitrary address.
The adapter populates the generator's main tape, then a single transition
dispatches to the fixed generation, decoding and interpretation pipeline.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2
open Generator (unaryInput)
open scoped Classical
noncomputable section

variable {A I : Type} {M : ℕ}

noncomputable abbrev Control (c : Code) (M : ℕ) := Generator.Input.Control ⊕ GeneratorPipeline.Control c M

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorNumberedTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective ROM serialization with numbered states, letters, and tracks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open IntegerMultiplication CommonAlphabet Universal

/-- A fixed read tuple has a finite table sending ranked actions to ROM branch digits. -/
noncomputable def branchTable {A I : Type} {M : ℕ} (ops : CNumbering (I → A × TM.Move))
    (enum : Tag A I ≃ Fin (M + 1)) (r : I → A) : List ℕ :=
  List.ofFn fun k => (enum (.branch r (some (ops.equiv.symm k)))).val

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExpandRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the computed input-expansion rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.ExpandRows

open CommonAlphabet IntegerMultiplication
open CNumbering (publicLetter bool ternary move)
variable {A : Type}

noncomputable abbrev body (a : CNumbering A) (w : ℕ) := (a.prod (.fin w)).sum (.fin w)

end Generator.ExpandRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxNumbering
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Program-dependent pointer and register numbers for the P192 compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

noncomputable def registerNames (sites : List Site) : List ℕ := 0 :: sites.map (fun u => touchedKey u.2)

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxTransition
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Symbol := ℕ ⊕ Site
noncomputable abbrev Heads := List (Option Symbol)
noncomputable abbrev Result := Option (Option Site × Option (ℕ × Option Symbol))
noncomputable abbrev Row := Option (Option Site × Option (Option Symbol))

noncomputable def rowAt (r : Result) (j : ℕ) : Row :=
  r.map fun (q, change) => (q, change.bind fun (i,a) => if i = j then some a else none)

noncomputable def readHead (heads : Heads) (i : ℕ) : Option Symbol := heads.getD i none

noncomputable def resolve (sites : List Site) (s : Site) : Option Site :=
  if sites.idxOf s < sites.length then some s else none

noncomputable def go (q : Option Site) : Result := some (q, none)

noncomputable def act (i : ℕ) (a : Option Symbol) (q : Option Site) : Result := some (q, some (i,a))

noncomputable def ret (heads : Heads) : Result :=
  ((readHead heads 0).bind Sum.getRight?).bind fun p => act 0 none (some p)

noncomputable def look (options : List (Option ℕ)) (sites : List Site) (heads : Heads)
    (scope : List ℕ) (i : ℕ) (branches : List ℕ) : Result :=
  let select (v : Option ℕ) := go (resolve sites (scope, branches.getD (options.idxOf v) 0))
  (readHead heads (i+1)).elim (select none) fun s => (s.getLeft?).bind (fun v => select (some v))

noncomputable def instruction (options : List (Option ℕ)) (sites : List Site) (heads : Heads)
    (scope : List ℕ) (args : List ℕ) : Result :=
  let op := args.getD 0 0
  let a := args.getD 1 0
  let b := args.getD 2 0
  if op = 0 then go none
  else if op = 1 then act (a+1) (some (.inl b)) none
  else if op = 2 then act (a+1) none none
  else if op = 3 then look options sites heads scope a (args.drop 2)
  else if op = 4 then (resolve sites (scope,b)).bind (fun p =>
    act 0 (some (.inr p)) (resolve sites (scope,a)))
  else if op = 5 then go (resolve sites (a :: scope,a))
  else if op = 6 then scope[a]?.bind (fun p => go (resolve sites (scope.drop a,p)))
  else none

noncomputable def step (options : List (Option ℕ)) (sites : List Site) (heads : Heads)
    (q : Option Site) : Result :=
  q.elim (ret heads) fun s => instruction options sites heads s.1 (fields s.2)

variable {A : Type} [Fintype A] (letter : A ↪ ℕ) (U : List (Prog.Loc A))

noncomputable def pcKey (q : Prog.Pc U) : Option Site :=
  q.map (fun p => site letter p.val)

noncomputable def symbolKey (a : Prog.Sym U) : Symbol :=
  Sum.map letter (fun p => site letter p.val) a

noncomputable def actionKey (a : SM.Action (Prog.Sym U)) : Option (Option Symbol) :=
  match a with
  | .skip => none
  | .pop => some none
  | .push v => some (some (symbolKey letter U v))

noncomputable def nativeAt (r : Option (Prog.Pc U × (Prog.Ix U → SM.Action (Prog.Sym U))))
    (j : Prog.Ix U) : Row :=
  r.map (fun (q, ops) => (pcKey letter U q, actionKey letter U (ops j)))

open _root_.OAI.Computability.IntegerMultiplication.Prog (pc)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ix)
open _root_.OAI.Computability.IntegerMultiplication.Prog (touched_mem)

end GeneratorSyntax.Transition

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a packed compiler row into its named-stack input -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress Transition

variable {A : Type} [Fintype A]

noncomputable def decodePC (sites : List Site) (n : ℕ) : Option Site :=
  if n = 0 then none else read sites (n-1)

noncomputable def decodeTop (aSize : ℕ) (sites : List Site) (n : ℕ) : Option Symbol :=
  if n = 0 then none
  else if n-1 < aSize then some (.inl (n-1))
  else (read sites (n-1-aSize)).map Sum.inr

/-- Convert the sparse source-register name to its position in a packed tuple. -/
noncomputable def slot (names : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else rank names (i-1) + 1

noncomputable def heads (aSize : ℕ) (sites : List Site) (packed : ℕ) : Heads :=
  let names := registerNames sites
  let base := aSize + size sites + 1
  (List.range (names.foldr max 0 + 2)).map fun j =>
    decodeTop aSize sites (CNumbering.digit base packed (slot names j))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackOutput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed destinations and action tuples for the structured stack compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress Generator.StackRows Transition

noncomputable def stateDigit (sites : List Site) (q : Option Site) : ℕ :=
  q.elim 0 fun s => rank sites s + 1

noncomputable def symbolDigit (aSize : ℕ) (sites : List Site) (s : Symbol) : ℕ :=
  s.elim id fun p => aSize + rank sites p

noncomputable def actionDigit (aSize : ℕ) (sites : List Site) (cmd : Option (Option Symbol)) : ℕ :=
  cmd.elim 0 fun push => push.elim 1 fun s => symbolDigit aSize sites s + 2

noncomputable def stackNames (sites : List Site) : List ℕ := 0 :: (registerNames sites).dedup.map Nat.succ

noncomputable def changeAt (change : Option (ℕ × Option Symbol)) (j : ℕ) : Option (Option Symbol) :=
  change.bind fun (i,a) => if i = j then some a else none

/-- Serialize a compiler row using the stack numbering and its little-endian action tuple. -/
noncomputable def output (aSize : ℕ) (sites : List Site) (r : Result) : Option (ℕ × ℕ) :=
  r.map fun (q,change) =>
    (stateDigit sites q, CNumbering.encodeBase (aSize + size sites + 2)
      ((stackNames sites).map fun j => actionDigit aSize sites (changeAt change j)))


end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed numerical transition rows for the structured-program compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Transition

/-- The input pair contains a state number and a packed tuple of register tops. -/
noncomputable def sourceRow (aSize : ℕ) (opts : List (Option ℕ)) (sites : List Site) (adr : ℕ × ℕ) :
    Option (ℕ × ℕ) :=
  output aSize sites (step opts sites (heads aSize sites adr.2) (decodePC sites adr.1))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed transition rows on a fixed register bank

The old tape order can omit unused register names. Compressing the fixed read
tuple into that order and expanding the command tuple in the opposite direction
retains every original transition. Each omitted head preserves its symbol.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Padding

open IntegerMultiplication CommonAlphabet

noncomputable def extract (b : ℕ) (positions : List ℕ) (reads : ℕ) : ℕ :=
  CNumbering.encodeBase b (positions.map (CNumbering.digit b reads))

noncomputable def one (b : ℕ) (positions : List ℕ) (reads acts j : ℕ) : ℕ :=
  let k := positions.idxOf j
  if k < positions.length then CNumbering.digit (b*3) acts k
  else 1 + 3 * CNumbering.digit b reads j

noncomputable def expand (b total : ℕ) (positions : List ℕ) (reads acts : ℕ) : ℕ :=
  CNumbering.encodeBase (b*3) ((List.range total).map (one b positions reads acts))

noncomputable def row (b total : ℕ) (positions : List ℕ) (orig : ℕ × ℕ → Option (ℕ × ℕ))
    (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  (orig (p.1, extract b positions p.2)).map (fun z => (z.1, expand b total positions p.2 z.2))

noncomputable def positions (sites : List Site) : List ℕ := 0 :: (Pack.stackNames sites).map Nat.succ

variable {X Q I J : Type}
variable (x : CNumbering X) (q : CNumbering Q) (i : CNumbering I) (j : CNumbering J) (e : I ↪ J)

noncomputable def coordinates : List ℕ := i.all.map fun u => (j.equiv (e u)).val

end GeneratorSyntax.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded execution of the numerically generated P192 machine

The physical rule, its initial state, and both public tape indices are explicit.
Consequently the bounded-run semantics applies to the same rule whose rows the
syntax compiler enumerates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet Schoolbook

variable {A : Type} [Fintype A] (p : Prog A)

noncomputable def inputTape : Index p := some (zeroStack (UnitSites p))

noncomputable def loaded (input : List A) : Index p → TM.Tape (Data p) := fun i =>
  if i = inputTape p then TM.Tape.loaded none (input.map (symbol p))
  else TM.Tape.loaded none []

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxSimulation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a structured program from its generated ROM on a fixed tape bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet
variable {A : Type} [Fintype A] {R : ℕ} (hR : 0 < R) (p : Prog A)

noncomputable def inputWords (xs : List A) (j : FixedTapes R) : List (Data p) :=
  if j = fixedInput hR then xs.map (symbol p) else []

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPublicRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing generated P192 programs on raw operand tapes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet
open IntegerMultiplication.Code (Cmd Ltr)
variable [Fintype Ltr] {R : ℕ} (hR : 0 < R)

noncomputable abbrev rawPair := Pipeline.srcWord Ltr.bit Ltr.sep

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct public machines for register-bounded digit commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet
open IntegerMultiplication.Code (Cmd Ltr)

variable [Fintype Ltr]

noncomputable def digitIndexNum (R : ℕ) : CNumbering (DigitIndex R) :=
  CNumbering.publicIndex (Padding.fixed R).option

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a dyadic chunk width with one stack program

A live record consists of three unary lists: the remaining exponent, the
current width, and the current number of chunks. Doubling the chunk count
uses list append. Halving the width uses the two-state stream transducer
`Toom.piece 2`. The exponent is input data throughout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Dyadic
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev State := Tally × Tally × Tally

/-- One round, applied when the remaining exponent is nonempty. -/
noncomputable def step (x : State) : State := (x.1.tail, Toom.piece 2 x.2.1, x.2.2 ++ x.2.2)

/-- The decoder state after `d` of `k` rounds at input length `n`. -/
noncomputable def stage (n k d : ℕ) : State :=
  (tally (k - d), tally (n ⌈/⌉ (2 ^ d)), tally (2 ^ d))

noncomputable def running (x : State) : Bool := !x.1.isEmpty

noncomputable def signal (x : State) : Bool × State :=
  (running x, bif running x then step x else x)

noncomputable def current (i : Index) := stage i.n i.k i.d
noncomputable def finish (i : Index) := stage i.n i.k i.k

/-- The actual result of a checked split, as two unary lists. -/
noncomputable def checked (p : Tally × Tally) : Option (Tally × Tally) :=
  if 2 ^ p.1.length ≤ p.2.length then
    some (tally (p.2.length ⌈/⌉ (2 ^ p.1.length)), tally (2 ^ p.1.length))
  else none

end Uniform.Dyadic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Encoders may retain different permanent marker tuples at different
physical addresses. The source machine sees only its data alphabet. -/
structure Frame (p : Track A B) (I : Type) where
  offset : I → ℤ
  enc : I → ℤ → A → B
  read_enc : ∀ i z a, p.read (enc i z a) = a
  write_enc : ∀ i z a v, p.write (enc i z a) v = enc i z v

variable {p : Track A B}

noncomputable def tape (f : Frame p I) (i : I) (T : Tape A) : Tape B :=
  ⟨f.offset i + T.pos, fun k => f.enc i (f.offset i + T.pos + k) (T.view k)⟩

noncomputable def config (f : Frame p I) (x : Config A Q I) : Config B Q I :=
  ⟨x.pc,fun j => tape f j (x.tape j)⟩

noncomputable def parked (route : Route I J) (f : Frame p I) (shelf : J → Tape B) (x : Config A Q I) :
    Config B Q J := ⟨x.pc,route.put (config f x).tape shelf⟩

end StagingBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def cfg (q : Reset.Phase) (p : ℤ) (f : ℤ → B) : Config B Reset.Phase Unit :=
  ⟨q, fun _ => Reset.atHead p f⟩

noncomputable def entry (T : I → Tape B) : Config B (I → Reset.Phase) I :=
  ⟨fun _ => .seekLeft, T⟩

noncomputable def done (fresh : I → ℤ → B) : Config B (I → Reset.Phase) I :=
  ⟨fun _ => .done, fun i => Reset.atHead 0 (fresh i)⟩

end StagingReset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPorts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def headOffset (o : ℤ) : Index I → ℤ
  | .inl true => o
  | _ => 0

end StagingPorts

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterAttempt
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A clocked and restartable physical attempt

One fixed transition function performs the guarded interpreter trial and its
physical rollback. On any unsuccessful trial the contents, heads and frontier
bits of every tape, including the clock tapes, return to their entry values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Attempt

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable abbrev rule [Fintype I] (blank : A) (m : Rule A Q I) :=
  Restart.rule (Budget.controller blank m) accept

noncomputable def entry (lo hi : I → ℤ) (x : Config A Q I) (T : Bool → Tape (Option Bool)) :=
  Timed.pack (Fence.marked lo hi false x)
    (⟨.inl .initialize_,T⟩ : ScheduleClock.ClockConfiguration)

end Uniform.Attempt

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical dispatch from a completed attempt to the output tape

A separate output tape is stationary until a trial reports success. On success
a charged transition selects the three-state copy table. A rejected trial halts
with exactly the tapes required for the next slot.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Release

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def active (blank : A) (x : Config A Q I) : Config A (Control Q) (Option I) :=
  ⟨.inl x.pc,(Copy.beginCopy blank x.tape).tape⟩

noncomputable def copying (x : Config A Copy.Phase (Option I)) : Config A (Control Q) (Option I) :=
  ⟨.inr x.pc,x.tape⟩

noncomputable def rule (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I)) :
    Rule A (Control Q) (Option I)
  | .inl q, heads =>
    match m q (fun i => heads (some i)) with
    | some (q',op) => some (.inl q', fun i => match i with
      | none => (heads none,.stay)
      | some j => op j)
    | none => if ok q then some (.inr .seek, fun i => (heads i,.stay)) else none
  | .inr q, heads => (out q heads).map (fun (q',op) => (.inr q',op))

end Uniform.Release

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterOutput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def finished {Q I : Type} : Restart.Control Q I → Bool
  | .inl _ => true
  | .inr _ => false

end Uniform.PublishedAttempt

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExpose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def cfg (s : State) (p k : ℤ) (n : ℕ) : Config (Option Bool) State Bool :=
  ⟨s, fun i => if i then word n k else cursor p⟩

noncomputable abbrev Bounded (s : ℕ) := FencedRun rule (fun _ => (-1 : ℤ)) (fun _ => (s : ℤ))

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExposeBoth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exposing both the candidate index and budget exponent in one physical call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose
open IntegerMultiplication TM

section
variable {A Q I : Type}

noncomputable def bankConfig (b : Bool) (x : Config A Q I) (w : I → Tape A) : Config A Q (Bool × I) :=
  ⟨x.pc, fun j => if j.1 = b then x.tape j.2 else w j.2⟩

end

/-- Four tapes, organised in two banks of one persistent cursor and one unary output. -/
noncomputable def bothRule := TapeSequence.rule (bankRule false rule) (bankRule true rule) .scan

noncomputable def tapes (i a : ℕ) (filled : Bool) (j : Bool × Bool) : Tape (Option Bool) :=
  let k := if j.1 then a else i
  if j.2 then word (if filled then k else 0) 0 else cursor k

noncomputable def bothStart (i a : ℕ) : Config (Option Bool) (State ⊕ State) (Bool × Bool) :=
  ⟨.inl .scan,tapes i a false⟩

noncomputable def bothDone (i a : ℕ) : Config (Option Bool) (State ⊕ State) (Bool × Bool) :=
  ⟨.inr .done,tapes i a true⟩

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotTracks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def tape (code : ℤ → A → D) (t : Tape A) : Tape (A × D) :=
  ⟨t.pos,fun k => (t.view k,code (t.pos+k) (t.view k))⟩

noncomputable def cfg (code : J → ℤ → A → D) (x : Config A Q J) : Config (A × D) Q J :=
  ⟨x.pc,fun j => tape (code j) (x.tape j)⟩

end Uniform.SlotTracks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotErase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Erasing a scheduler tally and rewinding to its marked origin -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotErase
open IntegerMultiplication TM

variable {D : Type}

noncomputable def interval (l n : ℕ) (p : ℤ) : Tape (Option Bool) :=
  ⟨p,fun d => if l ≤ p+d ∧ p+d < n then some true else none⟩

noncomputable def cfg (code : ℤ → Option Bool → D) (q : State) (l n : ℕ) (p : ℤ) :
    Config (Option Bool × D) State Unit :=
  ⟨q,fun _ => SlotTracks.tape code (interval l n p)⟩

end Uniform.SlotErase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The extra tapes keep their contents and head positions while the schedule
updates its index and clock exponent. -/
noncomputable def mount (blank mark : A) (cnt : Bool → TM.Tape Bool) (work : I → TM.Tape A) :
    Index I → TM.Tape A
  | .inl j => mapTape (letter blank mark) (cnt j)
  | .inr j => work j

noncomputable def counters (blank mark : A) (i a : ℕ) (work : I → TM.Tape A) :=
  mount blank mark (RoundControl.cfg .offer i a).tape work

noncomputable def rule [Finite A] (blank mark : A) (start : Q)
    (trial : TM.Rule A Q (Index I)) (accept : Q → Bool) : TM.Rule A (PC Q) (Index I) := by
  classical
  exact fun pc v =>
    match pc with
    | .inr q =>
      match trial q v with
      | some (q',ops) => some (.inr q',ops)
      | none => if accept q then none else some (.inl .offer, fun j => (v j, .stay))
    | .inl st =>
      let observed := fun j => decide (v (.inl j) = mark)
      (RoundControl.rule st observed).map fun (st',ops) =>
        (continuation start st', fun
          | .inl j => (letter blank mark (ops j).1, (ops j).2)
          | .inr j => (v (.inr j), .stay))

noncomputable def enter (c : TM.Config A Q (Index I)) : TM.Config A (PC Q) (Index I) :=
  ⟨.inr c.pc, c.tape⟩

noncomputable def slot (blank mark : A) (start : Q) (work : I → TM.Tape A) (i a : ℕ) :
    TM.Config A (PC Q) (Index I) := ⟨.inr start, counters blank mark i a work⟩

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMachineRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness, time, and space of the physical round loop

A restartable executor operates on the whole tape family and returns the current
slot's result. A failed slot restores its entry layout. The outer control checks
this return, updates the two persistent counters and starts the next attempt.
The proof combines exact physical traces and common absolute head intervals
through successive attempts and rounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

open IntegerMultiplication

noncomputable def bounded {A Q I : Type} (m : TM.Rule A Q I) (lo hi : I → ℤ)
    (x z : TM.Config A Q I) (bound : ℕ) : Prop :=
  ∃ t ≤ bound, FencedRun m lo hi x t z

noncomputable def delivered {A Q I α : Type} (m : TM.Rule A Q I) (lo hi : I → ℤ)
    (P : α → TM.Config A Q I → Prop) (x pending : TM.Config A Q I) (bound : ℕ) :
    Option α → Prop
  | some y => ∃ z, bounded m lo hi x z bound ∧ TM.advance m z = none ∧ P y z
  | none => bounded m lo hi x pending bound

noncomputable def first {α : Type} (left right : Option α) : Option α :=
  match left with | some t => some t | none => right

variable {A Q I α : Type} [Finite A]
variable (blank mark : A) (start : Q) (trial : TM.Rule A Q (Index I)) (accept : Q → Bool)
    (work : I → TM.Tape A)

/-- The executor's result includes its actual partial-machine trace, in the joint
fence and charged through copying/cleanup. A rejected attempt restores the exact
physical tape contents and head positions. -/
noncomputable def AttemptReturns (lo hi : Index I → ℤ) (P : α → TM.Config A (PC Q) (Index I) → Prop)
    (answer : ℕ → ℕ → Option α) (charge : ℕ → ℕ → ℕ) (i a : ℕ) : Prop :=
  ∃ (t : ℕ) (z : TM.Config A Q (Index I)), t ≤ charge i a ∧
    FencedRun trial lo hi ⟨start, counters blank mark i a work⟩ t z ∧
    TM.advance trial z = none ∧
    match answer i (2^a) with
    | some v => accept z.pc = true ∧ P v (enter z)
    | none => accept z.pc = false ∧ z.tape = counters blank mark i a work

variable {blank mark start trial accept work}
variable {lo hi : Index I → ℤ} {P : α → TM.Config A (PC Q) (Index I) → Prop}
    {answer : ℕ → ℕ → Option α} {charge : ℕ → ℕ → ℕ}

/-- At the end of a round the unsuccessful branch is the zero index of the next round. -/
noncomputable def rangeStart (blank mark : A) (start : Q) (work : I → TM.Tape A) (i : ℕ) :
    ℕ → TM.Config A (PC Q) (Index I)
  | 0 => slot blank mark start work 0 i
  | a+1 => slot blank mark start work i a

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduler cursor, unary candidate input, and binary clock tape layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM Timed
open _root_.OAI.Computability.NearSquareRoot.Uniform.Timed (mapTape)
variable {A Q I : Type} [DecidableEq I]

noncomputable def raw (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (i : ℕ) : Config A Q I :=
  ⟨start,fun j => if j=idx then
    ⟨0,fun p => if ((RoundExpose.word i 0).view p).isSome then mark else blank⟩ else input j⟩

noncomputable def clock (a : ℕ) (b : Bool) := RoundExpose.word (if b then a else 0) 0

noncomputable def tally (idx : I) : Bool → Bank I
  | false => some (.inl idx)
  | true => some (.inr true)

noncomputable def port (idx : I) : Bool × Bool ↪ Axis I where
  toFun j := if j.2 then .inr (tally idx j.1) else .inl j.1
  inj' := by
    rintro ⟨b,c⟩ ⟨b',c'⟩ h
    cases b <;> cases c <;> cases b' <;> cases c' <;> simp_all [tally]

noncomputable def tags (idx : I) (i a : ℕ) (j : Bank I) (p : ℤ) : Option Bool :=
  match j with
  | some (.inl k) => if k=idx then (RoundExpose.word i 0).view p else none
  | some (.inr true) => (RoundExpose.word a 0).view p
  | _ => none

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def config (e : J → Equiv.Perm A) (x : Config A Q J) : Config A Q J :=
  ⟨x.pc,fun j => tape (e j) (x.tape j)⟩

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditional phase dispatch for a physical scheduler slot

After preparing the workspace, run the trial on the same tapes. Acceptance
halts at the trial's output. A rejected trial passes the tapes to cleanup,
whose halting configuration is the completed retry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotDispatch

open IntegerMultiplication TM
open TapeSequence (relabel)

variable {A P T C I : Type}

noncomputable def rule (prep : Rule A P I) (trial : Rule A T I) (cleanup : Rule A C I)
    (beginTrial : T) (beginCleanup : C) (accept : T → Bool) : Rule A (PC P T C) I :=
  TapeSequence.rule prep (after trial cleanup beginCleanup accept) (.inl beginTrial)

end Uniform.SlotDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotPreparation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation and retraction of both unary slot parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

noncomputable def one (idx : I) (b : Bool) : Unit ↪ Axis I where
  toFun _ := .inr (tally idx b)
  inj' := fun _ _ _ => Subsingleton.elim _ _

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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

noncomputable def trial (m : Rule D Q (Bank I)) : Rule (Option Bool × D) Q (Axis I) :=
  CommonTapes.rule bankPort (SlotTracks.dataRule m)

noncomputable def mount (frame : Axis I → Tape (Option Bool × D)) (tag : Bank I → ℤ → Option Bool)
    (x : Config D Q (Bank I)) : Config (Option Bool × D) Q (Axis I) :=
  CommonTapes.config bankPort frame (SlotTracks.dataCfg tag x)

variable (m : Rule D Q (Bank I)) (frame : Axis I → Tape (Option Bool × D))
    (tag : Bank I → ℤ → Option Bool)

@[simp] theorem mount_pc (x : Config D Q (Bank I)) : (mount frame tag x).pc = x.pc := rfl

@[simp] theorem mount_bank (x : Config D Q (Bank I)) (j : Bank I) :
    (mount frame tag x).tape (.inr j) = SlotTracks.dataTape (tag j) (x.tape j) := by
  apply CommonTapes.extend_apply

end Uniform.SlotLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One restarting scheduler executor, from a single indexed candidate machine

The candidate receives its index in unary on an ordinary data tape. Generation
and interpretation of the indexed code run under the binary budget clock.
At an unsuccessful return the input, both scheduler cursors, all scratch
tapes, and every absolute fence and snapshot mark equal their entry values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot
open IntegerMultiplication TM SlotLayout
variable {A Q I : Type} [Fintype I] [DecidableEq I]

noncomputable abbrev TrialPC (Q I : Type) :=
  Release.Control (Restart.Control ((Bool × Q) × SM.PC Bool ScheduleClock.State Bool) (I ⊕ Bool))
noncomputable abbrev PC (Q I : Type) := SlotDispatch.PC Prep (TrialPC Q I) Prep

noncomputable def trialStart (start : Q) : TrialPC Q I := .inl (.inl (.inl ((false,start),.inl .initialize_)))
noncomputable def entry : PC Q I := .inl (.inl .scan)
noncomputable def accepted : PC Q I → Bool := SlotDispatch.accepted PublishedAttempt.accepted

noncomputable def answer (m : Rule A Q I) (start : Q) (input : I → Tape A) (idx : I) (blank mark : A)
    (lo hi : I → ℤ) (i budget : ℕ) :=
  Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1)) budget
    (Fence.marked lo hi false (_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw start input idx blank mark i))

end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplicationInputs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite input families and the scheduler's absolute linear space radius -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

/-- Construct the finite index of a pair of strings without converting the inputs
through integer values, thereby retaining all leading zeroes. -/
noncomputable def inputOfLists (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n) (hy : y.length = n) :
    Input n := ⟨(fun k => x.get (k.cast hx.symm), fun k => y.get (k.cast hy.symm)), hn⟩

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplication
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of uniform multiplication to a restartable physical executor

The physical input setup and the slot executor are each a single finite-control
machine. A slot receives the index and the clock exponent on the two counter
heads. Every failed slot restores its full tape layout. The hypotheses below
separate these implementation obligations from the time and space analysis of
the round controller.

The polynomial fallback is used to bound the space of one halting execution.
Determinism identifies its halting time with that witnessed by each of the
arbitrarily fast comparison candidates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

open IntegerMultiplication Filter

variable {A G Q I σ α : Type}

/-- Components used for every bit length and requested exponent. -/
structure MultiplierDriver (A G Q I σ α : Type) where
  bit : Bool → A
  sep : A
  blank : A
  mark : A
  inp : I
  out : I
  setup : TM.Rule A G (Index I)
  beginSetup : G
  executor : TM.Rule A Q (Index I)
  beginTrial : Q
  accept : Q → Bool
  work : (n : ℕ) → Input n → I → TM.Tape A
  tick : σ → Schedule.Tick σ α
  candidate : (n : ℕ) → Input n → ℕ → σ

namespace MultiplierDriver

variable (d : MultiplierDriver A G Q I σ α)

noncomputable def initial (n : ℕ) (x : Input n) :=
  initialConfig d.beginSetup (.inr d.inp : Index I) d.bit d.sep d.blank (xbits x) (ybits x)

noncomputable def output (n : ℕ) (x : Input n) (tape : Index I → TM.Tape A) : Prop :=
  ∃ z : List Bool, TM.whole d.blank (z.map d.bit) (tape (.inr d.out)) ∧
    z.length = 2*n ∧ bitValue z = bitValue (xbits x) * bitValue (ybits x)

noncomputable def answer (n : ℕ) (x : Input n) (i b : ℕ) := Schedule.tryFor d.tick b (d.candidate n x i)

variable [Finite A]
noncomputable abbrev outer := rule d.blank d.mark d.beginTrial d.executor d.accept
noncomputable abbrev physical :=
  TapeSequence.rule d.setup d.outer (.inr d.beginTrial : PC Q)

/-- The finite machines are independently charged at their actual tape transition
level. The only comparison bound here is on successful fixed-index attempts. -/
structure Implements (D E C K p : ℕ) : Prop where
  letters : Function.Injective d.bit ∧ (∀ b, d.bit b ≠ d.sep ∧ d.bit b ≠ d.blank) ∧
    d.sep ≠ d.blank ∧ d.blank ≠ d.mark
  origins : ∀ n x j, (d.work n x j).pos = 0
  prepare : ∀ n x, ∃ t z, t ≤ D*(n+1) ∧
    Trace (TM.advance d.setup) (d.initial n x) t z ∧ TM.advance d.setup z = none ∧
    z.tape = counters d.blank d.mark 0 0 (d.work n x)
  slots : ∀ n x i a, let r : ℤ := E*(n+i+a+1 : ℕ)
    AttemptReturns d.blank d.mark d.beginTrial d.executor d.accept (d.work n x)
      (fun _ => -r) (fun _ => r) (fun _ c => d.output n x c.tape) (d.answer n x)
      (fun j e => C*(2^e+j+e+1)) i a
  fallback : ∀ n x, ∃ t v, d.answer n x 0 t = some v ∧ t ≤ K*(n+1)^p
  fast : ∀ j : ℕ, ∃ (i : ℕ) (H : ℝ), 0 ≤ H ∧ ∀ᶠ n in atTop, ∀ x : Input n,
    ∃ t v, d.answer n x i t = some v ∧
      (t : ℝ) ≤ H*n*logScale n ^ ((1 : ℝ)/2 + 1/(j+2 : ℝ))

end MultiplierDriver
end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform multiplication from one finite indexed candidate interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot
open IntegerMultiplication TM ScheduleMachine Filter
variable {A Q I G : Type}

/-- The interpreter reads the actual multiplication input on one tape and its
unary index on another. Its finite transition table is fixed across all slots. -/
structure Source (A Q I : Type) where
  m : Rule A Q I
  start : Q
  inp : I
  idx : I
  out : I
  blank : A
  sep : A
  bit : Bool → A
  unary : A
  decode : A → Option Bool

namespace Source
variable (s : Source A Q I) [Fintype I] [DecidableEq I]

noncomputable def input (n : ℕ) (x : Input n) :=
  (initialConfig s.start s.inp s.bit s.sep s.blank (xbits x) (ybits x)).tape

noncomputable def Valid (n : ℕ) (x : Input n) (z : List Bool) : Prop :=
  z.length=2*n ∧ bitValue z=bitValue (xbits x)*bitValue (ybits x)

noncomputable def candidate (n : ℕ) (x : Input n) (i : ℕ) :=
  SlotLayout.raw s.start (s.input n x) s.idx s.blank s.unary i

/-- The local data needed from the candidate interpreter. Soundness refers to
its raw literal output, and comparison runs include the time spent generating
their own fixed-index programs. The polynomial candidate is required for all
lengths. Each speed comparison is eventual in the input length. -/
structure Runs (lo hi : ℕ → I → ℤ) (K p : ℕ) : Prop where
  letters : Function.Injective s.bit ∧ (∀ b, s.bit b≠s.sep ∧ s.bit b≠s.blank) ∧ s.sep ≠ s.blank
  separate : s.out≠s.idx ∧ s.out≠s.inp ∧ s.idx≠s.inp
  decoding : s.decode s.blank=none ∧ ∀ b, s.decode (s.bit b)=some b
  sound : ∀ n (x : Input n) i {t y}, Trace (advance s.m) (s.candidate n x i) t y →
    advance s.m y=none → ∃ z, Valid n x z ∧ whole s.blank (z.map s.bit) (y.tape s.out)
  fallback : ∀ n (x : Input n), ∃ t y, FencedRun s.m (lo n) (hi n) (s.candidate n x 0) t y ∧
    advance s.m y=none ∧ t+1≤K*(n+1)^p
  fast : ∀ j : ℕ, ∃ i : ℕ, ∃ H : ℝ, 0≤H ∧ ∀ᶠ n in atTop, ∀ x : Input n,
    ∃ t y, FencedRun s.m (lo n) (hi n) (s.candidate n x i) t y ∧ advance s.m y=none ∧
      ((t+1 : ℕ) : ℝ) ≤ H*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))

/-- The fixed physical fences used by the installer and executor. -/
structure Comparison (lo hi : ℕ → I → ℤ) (width K p : ℕ) : Prop
    extends s.Runs lo hi K p where
  origin : ∀ n j, lo n j ≤ 0 ∧ 0 ≤ hi n j
  widths : ∀ n, (∑ j, (hi n j+1-lo n j).toNat) ≤ width*(n+1)

end Source
end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute cell contents during installation of the shared raw tape fences -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotInstall
open IntegerMultiplication TM
variable {A I Q : Type}

noncomputable def base (q : Q) (contents : I → ℤ → A) : Config A Q I :=
  ⟨q, fun j => ⟨0,contents j⟩⟩

noncomputable def paint (contents : I → ℤ → A) (L : ℕ) (origin right : Bool) (left : I → Bool)
    (j : I) (p : ℤ) : Fence.Symbol A :=
  (contents j p, (origin && decide (p=0)) || (left j && decide (p = -(L:ℤ))),
    (origin && decide (p=0)) || (right && decide (p = (L:ℤ))))

noncomputable def atOrigin (c : Fence.Symbol A) := c.2.1 && c.2.2

noncomputable def rightEnd (c : Fence.Symbol A) := !c.2.1 && c.2.2

noncomputable def stamp (b : Bool) (c : Fence.Symbol A) : Fence.Symbol A := (c.1,b,b)

noncomputable def writeRight (c : Fence.Symbol A) : Fence.Symbol A := (c.1,c.2.1,true)

noncomputable def writeLeft [DecidableEq I] (g j : I) (c : Fence.Symbol A) : Fence.Symbol A :=
  if j = g then c else (c.1,true,c.2.2)

noncomputable def originRule (b : Bool) : Rule (Fence.Symbol A) Bool I
  | false,h => some (true, fun j => (stamp b (h j),.stay))
  | true,_ => none

noncomputable def loaded [DecidableEq I] (inp : I) (blank : A) (s : List A) (j : I) : Tape A :=
  Tape.loaded blank (if j=inp then s else [])

noncomputable def plain [DecidableEq I] (inp : I) (blank : A) (s : List A) (j : I) : Tape (Fence.Symbol A) :=
  Tape.loaded (FenceInit.plain blank) ((if j=inp then s else []).map FenceInit.plain)

end Uniform.SlotInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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

noncomputable def atHead (f : ℤ → A) (p : ℤ) : Tape A :=
  ⟨p, fun k => f (p+k)⟩

noncomputable def layout (positive : I → Bool) (f : I → ℤ → A) (p : ℕ) (q : Bool) : Config A Bool I :=
  ⟨q,fun j => atHead (f j) (gaugePos positive j p)⟩

@[simp] theorem layout_zero_tape (positive : I → Bool) (f : I → ℤ → A) (q : Bool) (j : I) :
    (layout positive f 0 q).tape j = ⟨0,f j⟩ := by simp [layout,atHead]

noncomputable def mark (positive : I → Bool) (f : I → ℤ → A) (L : ℕ) (edit : I → A → A) : I → ℤ → A :=
  fun j => Function.update (f j) (gaugePos positive j L) (edit j (f j (gaugePos positive j L)))

/-- The Boolean state is false on the outward scan and true on the return. -/
noncomputable def rule (positive : I → Bool) (gauge : I) (stop origin : A → Bool)
    (edit : I → A → A) : Rule A Bool I := fun q heads =>
  if q then
    if origin (heads gauge) then none
    else some (true,fun j => (heads j,direction false (positive j)))
  else
    if stop (heads gauge) then some (true,fun j => (edit j (heads j),.stay))
    else some (false,fun j => (heads j,direction true (positive j)))

end Uniform.InstallPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a symmetric fence on every raw tape

The first outward pass reads the input and marks its first trailing blank on
every tape. In each of the next two passes a different head measures that
distance by scanning to its right marker while all other heads move left.
Both passes rewind to the temporary origin stamps. The final tick at the
origin erases the stamps, leaving just the two endpoints and the original data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotInstall
open IntegerMultiplication TM
variable {A I : Type} [DecidableEq I]

noncomputable def left (reference : I) : Rule (Fence.Symbol A) Bool I :=
  InstallPass.rule (along reference) reference rightEnd atOrigin (writeLeft reference)

end Uniform.SlotInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed packed-input prelude_ for the uniform multiplication driver

An input of two `n`-bit words has one separating symbol. The installer reads
the entire packed input, so the shared signed radius is exactly `2*n+1`.
The physical setup includes the stationary transition that stamps rollback
origins and initializes the two scheduler heads.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout

variable {A Q I : Type}

variable (s : Source A Q I) [Fintype I] [DecidableEq I] [DecidableEq A]

noncomputable def packed (n : ℕ) (x : Input n) := (xbits x).map s.bit ++ [s.sep] ++ (ybits x).map s.bit

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledSeed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The intermediate fence measured on the index tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledBroadcast
variable {A I : Type} [DecidableEq I]

/-- Only the auxiliary head has measured the right endpoint. The two
temporary origin bits remain set on every tape. -/
noncomputable def seed (f : I → ℤ → A) (L : ℕ) (aux : I) (j : I) : ℤ → Fence.Symbol A :=
  SlotInstall.paint f L true (decide (j=aux)) (fun _ => false) j

end Uniform.SlotScaledBroadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledBroadcast
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Broadcasting a measured fence to every head

The auxiliary tape carries a right-end bit at the measured absolute radius.
All heads advance to it, mark it, and rewind. Two mirrored passes then mark
the left boundary on every tape, using distinct input and auxiliary gauges.
The final stationary step removes the temporary origin bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledBroadcast
open IntegerMultiplication TM SlotInstall
open _root_.OAI.Computability.NearSquareRoot.Uniform.SlotInstall (left)
variable {A I : Type} [DecidableEq I]

noncomputable def copy (aux : I) : Rule (Fence.Symbol A) Bool I :=
  InstallPass.rule (fun _ => true) aux rightEnd atOrigin (fun _ => writeRight)

noncomputable def rule (inp aux : I) : Rule (Fence.Symbol A) PC I :=
  TapeSequence.rule (copy aux)
    (TapeSequence.rule (left aux) (TapeSequence.rule (left inp) (originRule false) false)
      (.inl false)) (.inl false)

end Uniform.SlotScaledBroadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledRuler
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Measuring a fixed multiple of the packed input length

In each of `D` passes the input and auxiliary heads move right together to
the first trailing blank. Only the input rewinds. After the last pass the
auxiliary head is at `D * L`; it sets its right boundary bit and rewinds.
All the other heads stay at the origin throughout. The number of passes is
stored in the finite control of the installer.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledRuler
open IntegerMultiplication TM
variable {A I : Type}

noncomputable def rule (D : ℕ) [DecidableEq I] [DecidableEq A] (inp aux : I) (blank : A) :
    Rule (Fence.Symbol A) (PC D) I
  | .scan r,h =>
    if r.val=0 then some (.home,fun j =>
      (if j=aux then SlotInstall.writeRight (h j) else h j,.stay))
    else if (h inp).1=blank then some (.back r, fun j => (h j,.stay))
    else some (.scan r,fun j => (h j,pick inp aux .right .right .stay j))
  | .back r,h =>
    if SlotInstall.atOrigin (h inp) then some (.scan (rewindCount r),fun j => (h j,.stay))
    else some (.back r,fun j => (h j,pick inp aux .left .stay .stay j))
  | .home,h =>
    if SlotInstall.atOrigin (h aux) then none
    else some (.home,fun j => (h j,pick inp aux .stay .left .stay j))

noncomputable def atHead {S : Type} (f : ℤ → S) (p : ℤ) : Tape S :=
  ⟨p,fun j => f (p+j)⟩

variable [DecidableEq I] [DecidableEq A]
noncomputable def layout {S Q : Type} (inp aux : I) (q : Q) (f : I → ℤ → S) (x y : ℕ) :
    Config S Q I :=
  ⟨q,fun j => atHead (f j) (pick inp aux (x : ℤ) y 0 j)⟩

noncomputable abbrev Contents := I → ℤ → Fence.Symbol A

noncomputable def bare (f : I → ℤ → A) (R : ℕ) : I → ℤ → Fence.Symbol A :=
  SlotInstall.paint f R true false (fun _ => false)

end Uniform.SlotScaledRuler

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledInstall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing an arbitrary fixed multiple of the input length as a fence -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledInstall
open IntegerMultiplication TM SlotInstall
variable {A I : Type} [DecidableEq I]

noncomputable def rule [DecidableEq A] (D : ℕ) (inp aux : I) (blank : A) : Rule (Fence.Symbol A) (PC D) I :=
  TapeSequence.rule (originRule true)
    (TapeSequence.rule (SlotScaledRuler.rule D inp aux blank) (SlotScaledBroadcast.rule inp aux)
      SlotScaledBroadcast.start) (.inl (SlotScaledRuler.start D))

end Uniform.SlotScaledInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def pointed {X : Type} (e : Alphabet X) (q : ℤ)
    (pending : List (Option Bool)) (past : List X) : Tape X :=
  let l := pending.map e.dst ++ [e.mark]
  zip e.blank q l.tail (l.head?.getD e.blank :: past)


/-- The canonical bounded word at an arbitrary head coordinate. -/
noncomputable def atPos {X : Type} (blank : X) (p : ℤ) (word : List X) : Tape X :=
  ⟨p,(Tape.loaded blank word).view⟩

end StagingCopy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingDigit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def stop : PC Q I := .inr fun _ => .done

end StagingDigit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External encodings of the fenced digit-product loop

The preparation command reverses both MSF words, checks and computes a dyadic
split, allocates a zero accumulator, and buildCursors the two cursors. On return
the used state is discarded and the accumulator is reversed to MSF order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

noncomputable abbrev Descriptor := Tally × Tally

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPhases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw digit-call interface for the fenced multiplier

The controller places delimiter-separated MSF digits on register one. A
returned MSF bit stream is encoded there before the accumulation phase. The
fixed conversions charge every bit and preserve the record on register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPhases

open IntegerMultiplication IntegerMultiplication.Code
open Schoolbook (raw)

open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.br)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.push)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.pop)

noncomputable def unparseFirst : Cmd :=
  .look 0 fun v => .join (.pop 0) <| match v with
  | some .node =>
    .look 0 fun v => .join (.pop 0) <| match v with
    | some (.bit b) => .join (.again 0) (.push 0 (.bit b))
    | _ => .pass
  | _ => .join Schoolbook.unloadCmd (.push 0 .sep)

/-- Convert the encoded pair in place to a delimiter-separated MSF tape. -/
noncomputable def unparsePair : Cmd := .join (.pop 0) (.tie unparseFirst)


open IntegerMultiplication.Bits ChunkTask
open ChunkPhases (Runs )

open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Ybase)

/-- Reuse P192's parser for a single binary list ending at the empty stack. -/
noncomputable def parseWord : Cmd := .tie codeY

end StagingPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open ChunkTask ChunkPhases

variable {I Q : Type} [Fintype I] [DecidableEq I]

noncomputable def callBudget (C n u ticks : ℕ) := 4*u+ticks+5*StagingOuter.radius C n+11

end StagingProduct

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The bead at each position has the same physical leaf as the corresponding bit. -/
noncomputable def bitstringBeads {m : ℕ} (bits : List Bool) (h : bits.length=m) : Fin m → Bead :=
  fun j => notify.symm (bits[j.val]'(h ▸ j.isLt))

variable {I : Type} (w : I → ℕ) (x : (i : I) → List (Dusk.Grain (w i)))

noncomputable def reshapeBy (u : List Tally × List (List Bool)) :=
  (Piecework.segment u.1 u.2.flatten).1

theorem send_count {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl

end PhysicalWalshSwapCodec

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorFrames
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing a physical packing pass, window sweep, and unpacking pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Space PhysicalWalshGrid

noncomputable def framePack (z : (Tree × Tree × Tree) × Tree) := ((z.1.1,z.2),z.1.2)
noncomputable def frameGate (z : Tree × Tree × Tree) := ((z.2.1,z.1),z.2.2)
noncomputable def frameUnpack (z : Tree × Tree) := (z.2,z.1)

theorem easy_framePack : Easy framePack :=
  ((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)

theorem easy_frameGate : Easy frameGate :=
  ((Easy.snd.compose Easy.fst).pair Easy.fst).pair (Easy.snd.compose Easy.snd)

theorem easy_frameUnpack : Easy frameUnpack := Easy.snd.pair Easy.fst

noncomputable def framePackCmd : Cmd := easy_framePack.choose
noncomputable def frameGateCmd : Cmd := easy_frameGate.choose
noncomputable def frameUnpackCmd : Cmd := easy_frameUnpack.choose

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual source ordinals and record volumes of the upper-slot interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Space

variable {a : ℕ} (W D : ℕ) (i j : Fin (a+1))

noncomputable def wingSource (z : Geometry) := SwapOrdinal.source (2^z.wing) (room (field 2 z.gap)) 1

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidatePermutationMeasurements
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted permutation code on every arithmetic candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters
open KernelPass.ComputableSyntax
open IntegerMultiplication Code Filter FixedLayer GeneratorSyntax CommonRegisters
open Benes.PackedBatchHeader

noncomputable def reserves (d : ℕ → ℕ) (p : Guess) : Prop :=
  d (exponent p) ≤ positionLow p ∧ d (exponent p) ≤ positionHigh p ∧
    ⌈Generator.midExponent (exponent p)⌉₊+2 ≤ positionHigh p ∧ d (exponent p) ≤ exterior p

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def joinUsage (u v : Usage) : Usage :=
  ⟨u.time+v.time+2,max u.space v.space,max (u.depth+1) v.depth⟩

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidthClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def Under (m : Usage) (w : ℕ) := m.time ≤ w ∧ m.space ≤ w ∧ m.depth ≤ w

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMajorant
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def ranksWeight (b n : ℕ) (o : Opcode.Op) :=
  2*b + 4*n + 2*((Opcode.target o).2+(Opcode.source o).2) + 12

noncomputable def literalWeight (b n : ℕ) (o : Opcode.Op) :=
  2*ranksWeight b n o + 20*(coeffWeight o)^3 + 20

/-- Computable coefficient for a single opcode and any valid live geometry. -/
noncomputable def perOp (M C K j b n : ℕ) (o : Opcode.Op) :=
  (M*((coeffWeight o)^2+1)*(C+1)+K+1)*(literalWeight b n o+2)^j

noncomputable def perWord (M C K j b n : ℕ) (ops : Opcode.Word) :=
  (ops.map (perOp M C K j b n)).sum

noncomputable def pivotLiteral (b n : ℕ) (o : Opcode.Op) := numericSpec b n [((Opcode.target o).2,(Opcode.source o).2)]

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWordBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frozen numerical cost of an effective native movement word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress InterchangeSpace

noncomputable def wordWeight (M C K j b n : ℕ) (ops : Opcode.Word) : ℕ :=
  InterchangeROMSequence.weight (perWord M C K j b n ops) ops.length

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCarve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed three-ruler carve and its header-free flattening machine

Both scans treat each record as an arbitrary tree. The input and output
represent the same sequence of records with different list boundaries.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankCarve

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Thin Space InterchangeSpace

structure Grid where
  p : ℕ
  d : ℕ
  t : ℕ
  hp : 1 ≤ p
  hd : 1 ≤ d
  ht : 1 ≤ t
  v : (Fin p × Fin d) × Fin t → Tree

namespace Grid

noncomputable def pre (x : Grid) := Series.natural x.p
noncomputable def mid (x : Grid) := Series.natural x.d
noncomputable def tail_ (x : Grid) := Series.natural x.t
noncomputable def wide_ (x : Grid) := x.pre.cart x.mid
noncomputable def flat (x : Grid) := stripe (x.wide_.cart x.tail_) x.v
noncomputable def nested (x : Grid) := stripe x.pre fun i => stripe x.mid fun j => stripe x.tail_ fun k => x.v ((i,j),k)
noncomputable def header (x : Grid) := (tally x.p,tally x.d,tally x.t)
noncomputable def query (x : Grid) := (send x.header).fork x.flat

theorem cells (x : Grid) : x.p*x.d*x.t ≤ x.flat.count := by
  rw [flat,stripe_simple,Task.forest_count]
  change _ ≤ (x.wide_.cart x.tail_).count+_+1
  simp only [wide_,pre,mid,tail_,Series.count_cart,Series.count_natural]
  omega

end Grid

noncomputable def rank {A : Type} (s : Series A) : Adopt (Series.natural s.count) s where
  cast := s.index.symm
  route {O} f := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have h : i < s.count := by simpa using hi
    rw [s.get f ⟨i,h⟩ hi, (Series.natural s.count).get _ ⟨i,by simpa using h⟩ hj]
    simp only [Series.index_symm,Function.comp_apply]
    rw [Series.get_natural _ (⟨i,h⟩ : Fin s.count)]

noncomputable def model {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hp : 0 < p.count) (hd : 0 < d.count) (ht : 0 < t.count) (v : (A × D) × T → Tree) : Grid :=
  ⟨p.count,d.count,t.count,hp,hd,ht,fun z => v ((p.follow z.1.1,d.follow z.1.2),t.follow z.2)⟩

end InterchangeROMBankCarve

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register-preserving traversal of a P192 forest

Each application of the row command runs above the unconsumed input. The
traversal parks the resulting row on register one and restores it in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code
open CommonRegisters Space

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowBody)

/-- Apply the compiled command to each row of a forest. -/
noncomputable def mapCommand (op : Cmd) : Cmd := .tie (rowBody op)

/-- The row command's working space plus the volume of the two forests
bounds all live registers and the return stack throughout the map. -/
noncomputable def mapSpace (S : ℕ) (input output : Tree) : ℕ := S + 50 * (input.count + output.count)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomTranspose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A three-register compiler for P192's narrow transpose

The finite number of fields determines the compiled sequence of scans. The
record dimension is a runtime input. The live data bound contains a single
input matrix, a single output matrix, and fixed multiples of one scan's
working volume. No charge for the number of scans enters the space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

/-- Extract each field from the same matrix and retain its column in output order. -/
noncomputable def transposeCommand {K : Type} [DecidableEq K] (cols : Series K) : Cmd :=
  seriesCommand (fun k => columnCommand (cols.explore.idxOf k)) cols.explore

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomBlend
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse narrow transpose with four P192 data registers

The input is a forest of columns and a same-height column of empty rows.
The interpreter parks the first column, recursively transposes the remaining
columns, and zips the first column onto the resulting rows. The parked
columns are disjoint parts of the initial input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

noncomputable def emptyRows {A : Type} (rows : List A) : Tree := Task.forest (fun _ => .atom false) rows

noncomputable def colForest {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :=
  Task.forest (fun k => Task.forest (fun a => v a k) rows) cols

noncomputable def rowForest {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :=
  Task.forest (fun a => Task.forest (v a) cols) rows

noncomputable def blendInput {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :=
  Tree.fork (colForest v rows cols) (emptyRows rows)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numeric row selections on occupied center blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.LoomRegisters NearSquareRoot.CommonRegisters NearSquareRoot.Space
  NearSquareRoot.GeneratorSyntax

noncomputable def amount (x y : Tree) := x.count + y.count + 1

noncomputable abbrev packed {P : Type} {b W : ℕ} (p : Series P) (hb : 0 < b) (v : P → Fin b → Tree) (u : Fin W) :=
  stripe p (fun x => stripe (Series.natural (BatchRows.groups b W))
    (fun h => v x (BatchRows.select hb u h)))

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composing bounded bank transformations on actual tree buffers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
open InterchangeROMBankCarve

noncomputable abbrev ruler {A D T : Type} (p : Series A) (d : Series D) (t : Series T) :=
  send (tally p.count,tally d.count,tally t.count)

noncomputable abbrev flat {A D T : Type} (p : Series A) (d : Series D) (t : Series T) (v : (A×D)×T → Tree) :=
  stripe ((p.cart d).cart t) v

noncomputable abbrev nested {A D T : Type} (p : Series A) (d : Series D) (t : Series T) (v : (A×D)×T → Tree) :=
  stripe p fun x => stripe d fun j => stripe t fun z => v ((x,j),z)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Rulers := Tree × Tree × Tree
noncomputable def duplicate (v : Tree × Tree) := (v.1,v)
noncomputable def entering (v : Rulers × (Tree × Tree)) := (v.2.1,v.1.2.2,v.1.1,v.2.2)
noncomputable def leaving (v : Rulers × (Tree × Tree × Tree)) := (v.2.1,v.1.2.1,v.2.2.2)

end InterchangeROMOuter.Wire

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix table rows in native interchange serialization order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {K L : Type} {p : ℕ}

/-- The input and output axes have independently supplied physical orders. -/
noncomputable def orderedCoefficients (input : Series K) (output : Series L) (M : Matrix L K (ZMod p)) :
    List (List ℕ) := output.tab fun i => input.tab fun j => (M i j).val

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableCorrect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the natural rectangle-gate matrices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open Interchange StageLedger StageRoute

variable {p : ℕ}

variable (g : Data)

structure FrameOK (r : B g → Rectangle (L g)) (I J : H g → L g) : Prop where
  src : ∀ (b : B g) (v : L g), g.src b v = decide (v ∈ (r b).sources)
  dst : ∀ (b : B g) (v : L g), g.dst b v = decide (v ∈ (r b).destinations)
  row : ∀ (i : H g), g.row i = I i
  col : ∀ (i : H g), g.col i = J i

variable {g} {r : B g → Rectangle (L g)} {I J : H g → L g}

noncomputable def eRole {side : Bool} (e : Endpoint r side) : Role := reserve e.1 e.2.1
noncomputable def qeRole {side : Bool} (z : Q g × Endpoint r side) : Role := active z.1 z.2.1 z.2.2.1
noncomputable def tRole {side : Bool} {s : H g → L g} (z : Q g × RankTerm r side s) : Role :=
  rankTerm z.1 z.2.1 (z.2.2.elim 0 fun b => b.1.1+1)

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageRoles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered register banks of a shared rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage

namespace Frame

noncomputable def labelChart (g : Frame) (side : Bool) (j v : ℕ) :=
  (side.toNat*queries g + j)*labels g+v

noncomputable def commonChart (g : Frame) (j b : ℕ) :=
  2*queries g*labels g + j*boxes g+b

noncomputable def reserveChart (g : Frame) (side : Bool) (v b : ℕ) :=
  2*queries g*labels g + queries g*boxes g + (side.toNat*labels g+v)*boxes g+b

noncomputable def localChart (g : Frame) (side : Bool) (j v b : ℕ) :=
  2*queries g*labels g + queries g*boxes g + 2*labels g*boxes g +
    ((side.toNat*queries g+j)*labels g+v)*boxes g+b

/-- The movement of a single output register, indexed by its input boundary.
The Boolean in an occupied slot requests the inverse chart when true. -/
noncomputable def leg (g : Frame) (stage : ℕ) (out : Role) : Role × Move :=
  let (tag,j,v,b) := out
  match stage,tag with
  | 0,1 => (label v, some (false,reserveChart g false v b))
  | 1,2 => (endpoint v b, some (false,localChart g false j v b))
  | 3,4 =>
    match b with
    | 0 =>
      let w := (minor g true)[v]?.getD 0
      (label w, some (false,labelChart g false j w))
    | b+1 => (rectangle j b, some (false,commonChart g j b))
  | 5,4 =>
    match b with
    | 0 =>
      let w := (minor g false)[v]?.getD 0
      (rankRow j v, some (true,labelChart g true j w))
    | b+1 => (rankRow j v, some (true,commonChart g j b))
  | 7,2 => (rectangle j b,some (true,localChart g true j v b))
  | 9,1 => (endpoint v b,some (true,reserveChart g true v b))
  | _,_ => (out,none)

/-- Expand an abstract matrix register into its ground-ring component rows.
Lane ranks are inner, so all components of one register are contiguous. -/
noncomputable def route (g : Frame) (lanes n : ℕ) : List (ℕ × Move) :=
  (bank g (n+1)).flatMap fun dest =>
    let (src,move) := leg g n dest
    (List.range lanes).map fun d => ((bank g n).idxOf src * lanes + d,move)

noncomputable def gate (g : Frame) (tag n : ℕ) : Table := (tag,bank g n,bank g (n+1))

/-- The six movement banks and five local tables in their execution order. -/
noncomputable def script (g : Frame) (lanes : ℕ) : List (InterchangeROM.Instruction Table Move) :=
  [.inr (route g lanes 0),.inr (route g lanes 1),.inl (gate g 0 2),
   .inr (route g lanes 3),.inl (gate g 1 4),.inr (route g lanes 5),
   .inl (gate g 2 6),.inr (route g lanes 7),.inl (gate g 3 8),
   .inr (route g lanes 9),.inl (gate g 4 10)]

end Frame
end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableMatrix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical rectangle matrices in the numbered stage banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open InterchangeROMStage

/-- Frame, modulus, lane count, inverse minor, base mixer and indexed query mixers.
Matrices are row-major coefficient lists. -/
noncomputable abbrev Parameters := Frame × ℕ × ℕ × List ℕ × List ℕ × List (List ℕ)

noncomputable def decode (c : Parameters) : Data where
  p := c.2.1
  labels := Frame.labels c.1
  rectangles := Frame.boxes c.1
  queries := Frame.queries c.1
  ranks := (Frame.minor c.1 true).length
  lanes := c.2.2.1
  src b v := Frame.incident c.1 false v b
  dst b v := Frame.incident c.1 true v b
  row i := ((Frame.minor c.1 true)[i]?).getD 0
  col i := ((Frame.minor c.1 false)[i]?).getD 0
  minor := read (Frame.minor c.1 true).length c.2.2.2.1
  base := read c.2.2.1 c.2.2.2.2.1
  query j := read c.2.2.1 ((c.2.2.2.2.2[j]?).getD [])

noncomputable def gateMatrix (c : Parameters) (t : Frame.Table) : List (List ℕ) :=
  normalize c.2.1 (matrix (decode c) t.1 (expandRoles t.2.1 c.2.2.1) (expandRoles t.2.2 c.2.2.1))

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerify
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Logical indices underlying the frame's ordinal parameters and incidence mask. -/
structure Realization (g : Frame) where
  rank : ℕ
  rect : Fin (boxes g) → Rectangle (Fin (labels g))
  sel : Bool → Fin rank → Fin (labels g)
  minor_length : ∀ s, (minor g s).length = rank
  minor_get : ∀ s (i : Fin rank), (minor g s)[i.val]? = some (sel s i).val
  incident_iff : ∀ s (v : Fin (labels g)) (b : Fin (boxes g)),
    incident g s v.val b.val = true ↔ v ∈ if s then (rect b).destinations else (rect b).sources

namespace Realization

variable {g : Frame} (r : Realization g)

noncomputable def endpointCode {s : Bool} (e : Endpoint r.rect s) : Role := endpoint e.1.val e.2.val.val

noncomputable def queryEndpointCode {s : Bool} (p : Fin (queries g) × Endpoint r.rect s) : Role :=
  queryEndpoint p.1.val p.2.1.val p.2.2.val.val

noncomputable def termCode {s : Bool} (p : Fin (queries g) × RankTerm r.rect s (r.sel s)) : Role :=
  rankTerm p.1.val p.2.1.val (p.2.2.elim 0 (fun b => b.val.val+1))

/-- The native register type at each of the eleven gate boundaries. -/
noncomputable def Boundary : ℕ → Type
  | 0 => Fin (labels g)
  | 1 => Fin (labels g) ⊕ Endpoint r.rect false
  | 2 => Fin (labels g) ⊕ (Fin (queries g) × Endpoint r.rect false)
  | 3 => Fin (labels g) ⊕ (Fin (queries g) × Fin (boxes g))
  | 4 => (Fin (labels g) ⊕ (Fin (queries g) × Fin (boxes g))) ⊕
      (Fin (queries g) × RankTerm r.rect true (r.sel true))
  | 5 => (Fin (labels g) ⊕ (Fin (queries g) × Fin (boxes g))) ⊕ (Fin (queries g) × Fin r.rank)
  | 6 => (Fin (labels g) ⊕ (Fin (queries g) × Fin (boxes g))) ⊕
      (Fin (queries g) × RankTerm r.rect false (r.sel false))
  | 7 => (Fin (labels g) ⊕ (Fin (queries g) × Fin (labels g))) ⊕ (Fin (queries g) × Fin (boxes g))
  | 8 => (Fin (labels g) ⊕ (Fin (queries g) × Fin (labels g))) ⊕
      (Fin (queries g) × Endpoint r.rect true)
  | 9 | 10 => Fin (labels g) ⊕ Endpoint r.rect true
  | _+11 => Fin (labels g)

noncomputable def rankCode (p : Fin (queries g) × Fin r.rank) : Role := rankRow p.1 p.2

/-- The ordinal tuple that a native register occupies in the running bank. -/
noncomputable def code : (n : ℕ) → r.Boundary n → Role
  | 0 => labelCode
  | 1 => Sum.elim labelCode r.endpointCode
  | 2 => Sum.elim labelCode r.queryEndpointCode
  | 3 => Sum.elim labelCode boxCode
  | 4 => Sum.elim (Sum.elim labelCode boxCode) r.termCode
  | 5 => Sum.elim (Sum.elim labelCode boxCode) r.rankCode
  | 6 => Sum.elim (Sum.elim labelCode boxCode) r.termCode
  | 7 => Sum.elim (Sum.elim labelCode queryCode) boxCode
  | 8 => Sum.elim (Sum.elim labelCode queryCode) r.queryEndpointCode
  | 9 | 10 => Sum.elim labelCode r.endpointCode
  | _+11 => labelCode

end Realization
end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyImage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

namespace Realization

variable {g : Frame} (r : Realization g)

theorem rank_codec : Codec (rankBank g) r.rankCode := by
  rw [rankBank,r.minor_length]
  exact prod_codec _ _ _ (fun z => z.2.2.1) (fun _ _ => rfl) (fun _ _ => rfl)

theorem endpoint_codec (s : Bool) : Codec (endpoints g s) (r.endpointCode (s:=s)) := by
  constructor
  · rintro ⟨⟨v,hv⟩,⟨⟨b,hb⟩,hi⟩⟩ ⟨⟨v',hv'⟩,⟨⟨b',hb'⟩,hi'⟩⟩ e
    obtain ⟨rfl,rfl⟩ : v = v' ∧ b = b' :=
      ⟨congrArg (fun z : Role => z.2.2.1) e,congrArg (fun z : Role => z.2.2.2) e⟩
    rfl
  · intro z
    constructor
    · intro h
      obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨hb,hi⟩ := List.mem_filter.mp hb
      let v' : Fin (labels g) := ⟨v,List.mem_range.mp hv⟩
      let b' : Fin (boxes g) := ⟨b,List.mem_range.mp hb⟩
      exact ⟨⟨v',⟨b',(r.incident_iff s v' b').mp hi⟩⟩,rfl⟩
    · rintro ⟨⟨v,b,h⟩,rfl⟩
      exact (endpoint_mem g s v b).mpr ⟨v.isLt,b.isLt,(r.incident_iff s v b).mpr h⟩

theorem queryEndpoint_codec (s : Bool) :
    Codec (queryEndpoints g s) (r.queryEndpointCode (s:=s)) := by
  constructor
  · rintro ⟨j,e⟩ ⟨j',e'⟩ h
    apply Prod.ext
    · exact Fin.ext (congrArg (fun z : Role => z.2.1) h)
    · apply (r.endpoint_codec s).injective
      exact congrArg (fun z : Role => endpoint z.2.2.1 z.2.2.2) h
  · intro z
    constructor
    · intro h
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨e,rfl⟩ := ((r.endpoint_codec s).image _).mp he
      exact ⟨(⟨j,List.mem_range.mp hj⟩,e),rfl⟩
    · rintro ⟨⟨j,e⟩,rfl⟩
      exact (queryEndpoint_mem g s j e.1 e.2.1).mpr
        ⟨j.isLt,e.1.isLt,e.2.1.isLt,(r.incident_iff s e.1 e.2.1).mpr e.2.2⟩

theorem term_injective (s : Bool) : Function.Injective (r.termCode (s:=s)) := by
  rintro ⟨⟨j,hj⟩,⟨⟨i,hi⟩,o⟩⟩ ⟨⟨j',hj'⟩,⟨⟨i',hi'⟩,o'⟩⟩ h
  obtain ⟨rfl,rfl⟩ : j = j' ∧ i = i' :=
    ⟨congrArg (fun z : Role => z.2.1) h,congrArg (fun z : Role => z.2.2.1) h⟩
  have hk := congrArg (fun z : Role => z.2.2.2) h
  cases o with
  | none => cases o' <;> simp_all [termCode,rankTerm]
  | some b =>
    cases o' with
    | none => simp [termCode,rankTerm] at hk
    | some c =>
      have bc : b = c := Subtype.ext (Fin.ext (Nat.succ.inj hk))
      subst c
      rfl

theorem term_codec (s : Bool) : Codec (terms g s) (r.termCode (s:=s)) := by
  refine ⟨r.term_injective s,?_⟩
  intro z
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    let j' : Fin (queries g) := ⟨j,List.mem_range.mp hj⟩
    let i' : Fin r.rank := ⟨i,r.minor_length s ▸ List.mem_range.mp hi⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(j',⟨i',none⟩),rfl⟩
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨hb,hm⟩ := List.mem_filter.mp hb
      let b' : Fin (boxes g) := ⟨b,List.mem_range.mp hb⟩
      have ho : (minor g s)[i]? = some (r.sel s i').val := r.minor_get s i'
      rw [ho] at hm
      exact ⟨(j',⟨i',some ⟨b',(r.incident_iff s (r.sel s i') b').mp hm⟩⟩),rfl⟩
  · rintro ⟨⟨j,⟨i,o⟩⟩,rfl⟩
    refine List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,?_⟩
    refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr ((r.minor_length s).symm ▸ i.isLt),?_⟩
    cases o with
    | none => exact List.mem_cons_self
    | some b =>
      apply List.mem_cons_of_mem _
      apply List.mem_map.mpr
      refine ⟨b.1.val,List.mem_filter.mpr ⟨List.mem_range.mpr b.1.isLt,?_⟩,rfl⟩
      rw [r.minor_get s i]
      exact (r.incident_iff s (r.sel s i) b.1).mpr b.2

end Realization
end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical ordinal of every native rectangle register -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open IntegerMultiplication.Strip

variable {g : Frame} (r : Realization g)

/-- Exact register coverage at every boundary of the eleven-instruction stage. -/
theorem code_codec (n : ℕ) : Codec (bank g n) (r.code n) := by
  have lb := label_codec (g:=g)
  have base := lb.append (box_codec (g:=g)) (bank_nodup g 3)
  have spec := lb.append (query_codec (g:=g)) (List.Nodup.of_append_left (bank_nodup g 7))
  match n with
  | 0 => exact lb
  | 1 => exact lb.append (r.endpoint_codec false) (bank_nodup g 1)
  | 2 => exact lb.append (r.queryEndpoint_codec false) (bank_nodup g 2)
  | 3 => exact base
  | 4 => exact base.append (r.term_codec true) (bank_nodup g 4)
  | 5 => exact base.append r.rank_codec (bank_nodup g 5)
  | 6 => exact base.append (r.term_codec false) (bank_nodup g 6)
  | 7 => exact spec.append box_codec (bank_nodup g 7)
  | 8 => exact spec.append (r.queryEndpoint_codec true) (bank_nodup g 8)
  | 9 => exact lb.append (r.endpoint_codec true) (bank_nodup g 9)
  | 10 => exact lb.append (r.endpoint_codec true) (bank_nodup g 10)
  | _+11 => exact lb

theorem code_mem (n : ℕ) (a : r.Boundary n) : r.code n a ∈ bank g n :=
  (r.code_codec n).mem a

theorem code_injective (n : ℕ) : Function.Injective (r.code n) := (r.code_codec n).injective

theorem physRank_lt (n : ℕ) (a : r.Boundary n) : (bank g n).idxOf (r.code n a) < (bank g n).length :=
  List.idxOf_lt_length_of_mem (r.code_mem n a)

noncomputable def physRank (n : ℕ) (a : r.Boundary n) : Fin (bank g n).length :=
  ⟨(bank g n).idxOf (r.code n a),r.physRank_lt n a⟩

theorem physRank_get (n : ℕ) (a : r.Boundary n) :
    (bank g n).get (r.physRank n a) = r.code n a :=
  List.getElem_idxOf (r.physRank_lt n a)

theorem physRank_bijective (n : ℕ) : Function.Bijective (r.physRank n) := by
  constructor
  · intro a b e
    exact r.code_injective n ((r.physRank_get n a).symm.trans
      ((congrArg (bank g n).get e).trans (r.physRank_get n b)))
  · intro i
    obtain ⟨a,ha⟩ := ((r.code_codec n).image _).mp (List.mem_of_getElem (l:=bank g n) (i:=i.val) rfl)
    refine ⟨a,Fin.ext ?_⟩
    change (bank g n).idxOf (r.code n a) = i.val
    rw [ha]
    exact (bank_nodup g n).idxOf_getElem i.val i.isLt

noncomputable def indexEquiv (n : ℕ) : r.Boundary n ≃ Fin (bank g n).length :=
  Equiv.ofBijective (r.physRank n) (r.physRank_bijective n)

@[simp] theorem indexEquiv_val (n : ℕ) (a : r.Boundary n) :
    ((r.indexEquiv n) a).val = (bank g n).idxOf (r.code n a) := rfl

/-- The actual typed traversal has precisely the compiled physical order. -/
noncomputable def order (n : ℕ) : Series (r.Boundary n) where
  explore := (List.finRange (bank g n).length).map (r.indexEquiv n).symm
  nodup := (List.nodup_finRange _).map (r.indexEquiv n).symm.injective
  complete a := List.mem_map.mpr ⟨(r.indexEquiv n) a,List.mem_finRange _,(r.indexEquiv n).symm_apply_apply a⟩

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableCoverage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source-row coverage of the five rectangle tables

Every emitted coefficient has an input register in the typed bank of its gate.
The lane also lies in the ground field's fixed lane range. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

open Interchange StageLedger

variable {g : Data} {r : B g → Rectangle (L g)} {I J : H g → L g}

open InterchangeROMStage (Frame)
open InterchangeROMStage.Frame (Realization)

/-- Stage table parameters with the serialized frame's row fields and masks. -/
noncomputable def fromFrame (f : Frame) (rank p lanes : ℕ) (minor base : ℕ → ℕ → ℕ)
    (query : ℕ → ℕ → ℕ → ℕ) : Data where
  p := p
  labels := f.labels
  rectangles := f.boxes
  queries := f.queries
  ranks := rank
  lanes := lanes
  src b v := f.incident false v b
  dst b v := f.incident true v b
  row i := ((f.minor true)[i]?).getD 0
  col i := ((f.minor false)[i]?).getD 0
  minor := minor
  base := base
  query := query

/-- Scalar input numbering in the destination-major, lane-minor bank. -/
noncomputable def slot {f : Frame} (r : Realization f) (n lanes : ℕ) (a : r.Boundary n × Fin lanes) : Ground :=
  (r.code n a.1,a.2.val)

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

noncomputable def laneOrder (lanes : ℕ) : Series (Fin lanes) :=
  ⟨List.finRange lanes,List.nodup_finRange _,List.mem_finRange⟩

/-- Serialization order of the ground components of a stage bank. -/
noncomputable def scalarOrder {f : Frame} (r : Realization f) (n lanes : ℕ) :
    Series (r.Boundary n × Fin lanes) := (r.order n).cart (laneOrder lanes)

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def gather {R L X U V : Type} [Field R] [Fintype V]
    (A : Matrix U V R) (x : Bank R L X V) : Bank R L X U := fun w z => A *ᵥ x w z

noncomputable def sweep (f : (X → R) → X → R) (x : Bank R L X U) : Bank R L X U :=
  fun w z u => f (fun a => x w a u) z

noncomputable def applyTag (t : Spec R V U m) (tag : X → Fin m → Bool) (out : Bool)
    (v w : Bank R L X U) : Bank R L X U := fun l z =>
  t.correct (tag z) out false *ᵥ v l z + t.correct (tag z) out true *ᵥ w l z

/-- The three live banks at the correction boundary are the saved first predictor
and the forward transforms of its check projection and of the input projection. -/
noncomputable def schedule (t : Spec R V U m) (half : R) (tag : X → Fin m → Bool)
    (fw bw : (X → R) → X → R) (P : Bank R L X V → Bank R L X V)
    (x : Bank R L X V) : Bank R L X V :=
  let px := P x
  let a := sweep fw (gather t.extract px)
  let b := sweep fw (gather t.extract x)
  let v := sweep bw (applyTag t tag false a b)
  let w := sweep bw (applyTag t tag true a b)
  let z := P (gather t.restore v)
  let w' := gather t.restore w
  let cube := P (P px)
  px - half • (cube - px) - z + w'

noncomputable def fibre {Y : Type} (key : Y → X) (w : L) (x : Bank R L X V) : V → Y → R :=
  fun i a => x w (key a) i

open IntegerMultiplication IntegerMultiplication.Port IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeSlots InterchangeSpectralFibre Support Interchange.StageScript

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalScript
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared finite bank script for selected ground-field repair

An instruction parks its first `k` rows and applies a leaf to the remaining bank.
A parked predictor or check row is read again at its original address. Only the
active suffix participates in a rectangle move or a spectral sweep.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open Matrix

/-- The physical functions realized by a fixed set of leaves on a single
layout and payload. The row encoder includes the entire row at all addresses. -/
structure LeafSemantics {E R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}
    (leaf : Leaf → List E → List E) (t : Spec R V U m) (half : R)
    (tag : X → Fin m → Bool) (fw bw : (X → R) → X → R)
    (advance : Bank R L X V → Bank R L X V)
    (wide : Bank R L X V → List E) (short : Bank R L X U → List E) : Prop where
  duplicate x : leaf .duplicate (wide x) = wide x ++ wide x
  stage x : leaf .stage (wide x) = wide (advance x)
  extract x y : leaf .extract (wide x ++ wide y) =
    wide y ++ (short (gather t.extract y) ++ short (gather t.extract x))
  forward a b : leaf .forward (short a ++ short b) = short (sweep fw a) ++ short (sweep fw b)
  correct a b : leaf .correct (short a ++ short b) =
    short (applyTag t tag false a b) ++ short (applyTag t tag true a b)
  backward a b : leaf .backward (short a ++ short b) = short (sweep bw a) ++ short (sweep bw b)
  restore u v w : leaf .restore (wide u ++ (short v ++ short w)) =
    (wide u ++ wide (gather t.restore w)) ++ wide (gather t.restore v)
  copyCube u v w : leaf .copyCube ((wide u ++ wide v) ++ wide w) =
    ((wide u ++ wide v) ++ wide w) ++ wide u
  finish u v w c : leaf .finish (((wide u ++ wide v) ++ wide w) ++ wide c) =
    wide (u - half • (c-u) - w + v)

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBounded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded execution of the ground repair script on P192 packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space InterchangeROM InterchangeROM.Parking

/-- The cost measures the active suffix. The clock includes every leaf once,
and the cap takes the maximum over consecutive tape configurations. -/
noncomputable def stageAllowance (leaf : Leaf → List Tree → List Tree) (charge : Leaf → List Tree → Allowance)
    (h : Tree) (xs : List Tree) (s : Step) : Allowance :=
  let inner := charge s.2 (xs.drop s.1)
  let v := max (packet h xs).count (packet h (applyStep leaf xs s)).count
  let overhead := 256*(v+1)
  ⟨inner.time + s.1*overhead, inner.cap+overhead, inner.depth+overhead⟩

noncomputable def allowance (leaf : Leaf → List Tree → List Tree) (charge : Leaf → List Tree → Allowance)
    (h : Tree) : List Step → List Tree → Allowance
  | [],xs => ⟨1,(packet h xs).count,0⟩
  | s::ss,xs =>
    let a := stageAllowance leaf charge h xs s
    let b := allowance leaf charge h ss (applyStep leaf xs s)
    ⟨a.time+b.time+2,max a.cap b.cap,max (a.depth+1) b.depth⟩

noncomputable def Realizes (leaf : Leaf → List Tree → List Tree) (dom : Leaf → List Tree → Prop)
    (charge : Leaf → List Tree → Allowance) (prog : Leaf → Cmd) (h : Tree) (env : Env) : Prop :=
  ∀ s x, dom s x → ∀ r base, DeckCap base r →
    let a := charge s x
    BoundedFits env (prog s) (pile 0 (packet h x) r) (pile 0 (packet h (leaf s x)) r)
      a.time (base+a.cap) a.depth

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical native rectangle geometry of a verified raw template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data
open InterchangeROMStage FlatAtlas InterchangeROMRepair

variable {j threshold : ℕ} {x : Data}

/-- The geometric fields used by the literal stage generator. -/
noncomputable def roleFrame (x : Data) : InterchangeROMStage.Frame :=
  (x.m,x.labels,x.rectangles,x.mask,x.row,x.col)

noncomputable def middleMatrix (x : Data) : Matrix (Fin x.rank) (Fin x.rank) (ZMod (x.modulusIndex+1)) :=
  Raw.interpret x.modulusIndex x.rank x.rank (Raw.read x.rank x.middle)

end Interchange.Template.Data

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

noncomputable def spec (x : Data) : Spec x.Ground x.WideIndex x.CheckIndex x.m :=
  Raw.decode x.modulusIndex (Raw.rowCount x.m) (Raw.checkCount x.m) x.m x.repair

noncomputable def half (x : Data) : x.Ground := (Raw.halfCode x.modulusIndex : ℕ)

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Feeding the verified source template to the grouped-stage coefficient compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open NearSquareRoot InterchangeROMRepair InterchangeROMStageTable InterchangeROMStage
  IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

/-- Serialize the stage parameters directly from the selected numerical template.
The `j`th query matrix is slot `1+j` of the same ground tape validated by the
repair predicate. The middle matrix and base matrix retain row-major order. -/
noncomputable def stageParameters (x : Template.Data) : Parameters :=
  (x.roleFrame, x.modulusIndex+1, Raw.rowCount x.m, x.middle, x.repair.getD 0 [],
    (List.range x.m).map fun j => x.repair.getD (1+j) [])

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive block matrices for the ordinary leaves of the repair script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Raw Matrix

noncomputable def vcat (r : ℕ) (f g : Mat) : Mat := fun i j => if i < r then f i j else g (i-r) j
noncomputable def hcat (c : ℕ) (f g : Mat) : Mat := fun i j => if j < c then f i j else g i (j-c)
noncomputable def zeros : Mat := fun _ _ => 0

/-- Repeat an arbitrary rectangular ground matrix on the diagonal, once per label. -/
noncomputable def perLabel (r c : ℕ) (f : Mat) : Mat := fun i j =>
  if i/r = j/c then f (i%r) (j%c) else 0

variable {P : Type*} [Primcodable P]

noncomputable def act {p : ℕ} (r c : ℕ) (f : Mat) (x : Fin c → ZMod (p+1)) := (interpret p r c f).mulVec x

@[simp] theorem act_zero {p r c : ℕ} (x : Fin c → ZMod (p+1)) : act r c zeros x = 0 := by
  ext j; simp [act,interpret,zeros,mulVec,dotProduct]

@[simp] theorem act_ident {p n : ℕ} (x : Fin n → ZMod (p+1)) : act n n ident x = x := by simp [act]

@[simp] theorem act_add {p r c : ℕ} (f g : Mat) (x : Fin c → ZMod (p+1)) :
    act r c (add f g) x = act r c f x + act r c g x := by simp [act,add_mulVec]

@[simp] theorem act_neg {p r c : ℕ} (f : Mat) (x : Fin c → ZMod (p+1)) :
    act r c (neg p f) x = -act r c f x := by simp [act,Matrix.neg_mulVec]

@[simp] theorem act_scale {p r c : ℕ} (a : ℕ) (f : Mat) (x : Fin c → ZMod (p+1)) :
    act r c (scale a f) x = (a : ZMod (p+1)) • act r c f x := by simp [act,smul_mulVec]

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric source matrices for the five ordinary repair leaves

One label bank has `n = labels * w` wide lanes and `c = labels * s` check
lanes. The block boundaries below match the parent script's saved banks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Raw Matrix

noncomputable def matrix (k : Kind) (p labels w s m half : ℕ) (t : Tape) : Mat :=
  let n := labels*w
  let c := labels*s
  match k with
  | .duplicate => vcat n ident ident
  | .extract =>
    let H := perLabel s w (atSlot t (1+m) w)
    vcat n (hcat n zeros ident) (vcat c (hcat n zeros H) (hcat n H zeros))
  | .restore =>
    let G := perLabel w s (atSlot t (2+m) s)
    vcat (n+n) (vcat n (hcat n ident zeros) (hcat n zeros (hcat c zeros G)))
      (hcat n zeros (hcat c G zeros))
  | .copyCube => vcat ((n+n)+n) ident (hcat (n+n) (hcat n ident zeros) zeros)
  | .finish =>
    hcat ((n+n)+n) (hcat (n+n) (hcat n (add ident (scale half ident)) ident) (neg p ident))
      (neg p (scale half ident))

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableDecode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a repair ROM slot to a physical matrix table

Each repair slot is a flat row-major blob. Both physical orders are explicit
lists of row numbers. Compiling the table is primitive recursive jointly in
the modulus, slot number, row pitch, both orders and every word on the ROM.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.InterchangeROMRepair

/-- Gather the ground residues in exactly the two supplied coordinate orders. -/
noncomputable def gatherRows (p : ℕ) (outIdx inIdx : List ℕ) (f : Raw.Mat) : List (List ℕ) :=
  outIdx.map fun i => inIdx.map fun j => f i j % (p+1)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def coefficients (p rows cols : ℕ) (f : Raw.Mat) :=
  gatherRows p (List.range rows) (List.range cols) f

noncomputable def applyMatrix {A : Type} {P : A → Type} {p c : ℕ} (r : ℕ) (f : Raw.Mat)
    (x : Vector P p c) : Vector P p r := fun a j => act r c f (x a j)

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the action of a spectral pass on every check lane

The numeric source positions are traversed once in the bank's physical order.
The row operation reads the shared header, and the compiler restores the
header and every lane position even when the bank is empty.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

noncomputable def packetCost (h : Tree) (xs ys : List Tree) (charges : List Allowance) : Allowance :=
  let v := packet h xs
  let w := packet h ys
  ⟨(xs.length+2)*(160*(v.count+1)) + (charges.map Allowance.time).sum,
    170*(v.count+1) + w.count + (charges.map Allowance.cap).foldr max 0,
    170*(v.count+1) + (charges.map Allowance.depth).foldr max 0⟩

noncomputable abbrev Run (env : Env) (c : Cmd) (x y : Tree) (p : Allowance) :=
  ∀ r base, DeckCap base r → BoundedFits env c (pile 0 x r) (pile 0 y r)
    p.time (base+p.cap) p.depth

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concatenating the field passes of a packed transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

variable {J A : Type} {D : A → Type}

noncomputable def fieldCost (s : Series A) (h : Tree) (enc : (a : A) → D a → Tree)
    (op : J → (a : A) → D a → D a) (cost : J → (a : A) → D a → Allowance) :
    List J → ((a : A) → D a) → Allowance
  | [], x => ⟨1,(packet h (s.tab fun a => enc a (x a))).count,0⟩
  | j::js, x =>
    let y a := op j a (x a)
    let u := packetCost h (s.tab fun a => enc a (x a)) (s.tab fun a => enc a (y a))
      (s.tab fun a => cost j a (x a))
    let v := fieldCost s h enc op cost js y
    ⟨u.time+v.time+2,max u.cap v.cap,max (u.depth+1) v.depth⟩

/-- Chronological arguments of the individual row programs in every pass. -/
noncomputable def calls (s : Series A) (op : J → (a : A) → D a → D a) :
    List J → ((a : A) → D a) → List (J × (a : A) × D a)
  | [], _ => []
  | j::js, x => s.tab (fun a => (j,⟨a,x a⟩)) ++ calls s op js (fun a => op j a (x a))

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBroadcast
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a comparison mark across its contiguous record payload

One fixed P192 command reads the two aligned streams. It takes the length of
each payload from its own list of values and emits that many copies of the
corresponding mark. The clock counts both the input and the output trees.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Broadcast

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

noncomputable abbrev Row := Tree × List Tree

noncomputable def repeatRow (row : Row) : List Tree := List.replicate row.2.length row.1
noncomputable def fields (rows : List Row) := (rows.map Prod.fst, rows.map Prod.snd, ())
noncomputable def answer (rows : List Row) := rows.map repeatRow

theorem replicate_cost (n : ℕ) (x : Tree) :
    n * size x ≤ size (List.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, size_cons, Nat.succ_mul]
    omega

theorem cell : Computes (fun row : Row => 2*size row + size (repeatRow row)) repeatRow := by
  let shape (r : Row) := (ruler r.2,r.1)
  have h : Easy shape := by dsimp [shape]; fun_prop
  have u := Computes.comp (generate (X:=Tree)) h
  have eq : ((fun i : Tally × Tree => List.replicate i.1.length i.2) ∘ shape) = repeatRow := by
    funext x
    simp [shape,repeatRow]
  rw [eq] at u
  apply u.mono
  intro r
  change size r + ((ruler r.2).length+1)*size r.1 ≤ _
  rw [ruler_length,Nat.add_mul,Nat.one_mul]
  have h₁ := replicate_cost r.2.length r.1
  have h₂ : size r.1 ≤ size r := by rw [size_prod]; omega
  dsimp only [repeatRow] at *
  omega

theorem row_sum (l : List Row) :
    costSum (fun r : Row => 2*size r + size (repeatRow r)) l ≤ 2*size l + size (answer l) := by
  induction l with
  | nil => simp [answer]
  | cons r l ih =>
    simp only [costSum_cons, size_cons, answer, List.map_cons] at *
    omega

theorem flat_size (l : List Row) : size l ≤ size (fields l) := by
  induction l with
  | nil => simp [fields]
  | cons r l ih =>
    simp only [fields,List.map_cons,size_cons,size_prod] at *
    omega

theorem universal : Task (fun l : List Row => size (fields l) + size (answer l))
    (fun l => send (fields l)) (fun l => send (answer l)) := by
  let reassemble (i : List Tree × List (List Tree) × Unit) :=
    zipFair (Tree.atom false) ([] : List Tree) (i.1,i.2.1)
  have hzip : Easy reassemble :=
    (Easy.fst.pair (Easy.snd.compose Easy.fst)).compose (easy_zip _ _)
  have h (l : List Row) : reassemble (fields l) = l := by
    dsimp only [reassemble,fields]
    rw [fair]
    simp
  have joined := (Computes.comp cell.mapping hzip).on fields
  change Task (fun l => size (fields l) + (size (reassemble (fields l)) +
    costSum (fun r : Row => 2*size r + size (repeatRow r)) (reassemble (fields l))))
    (fun l => send (fields l)) (fun l => send (answer (reassemble (fields l)))) at joined
  simp only [h] at joined
  refine joined.bound 4 (fun l => ?_)
  have h₁ := row_sum l
  have h₂ := flat_size l
  omega

/-- The task is instantiated on the universal tree-list interface once, independently
of comparison alphabets, data alphabets and all layout dimensions. -/
noncomputable def command : Cmd := universal.choose
noncomputable def factor : ℕ := universal.choose_spec.choose + 1

noncomputable def input {A : Type} {D : A → Type} (rows : Series A) (payload : (a : A) → Series (D a))
    (mark : A → Tree) (v : (a : A) → D a → Tree) : Tree :=
  Task.forest id [stripe rows mark, stripe rows (fun a => stripe (payload a) (v a))]

noncomputable def output {A : Type} {D : A → Type} (rows : Series A) (payload : (a : A) → Series (D a))
    (mark : A → Tree) : Tree :=
  stripe rows fun a => stripe (payload a) fun _ => mark a

end InterchangeROMRepair.Physical.Broadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register datapath for one selected-field spectral pass

The single recursive field mover receives one copy of the data row. A second
copy supplies the ordinary coefficients, and a third supplies payload lengths
for broadcasting the separately generated comparison marks. Each component
runs on the same shape header and leaves the background deck intact.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

noncomputable abbrev Run (env : Env) (c : Cmd) (x y : Tree) (a : Allowance) : Prop :=
  ∀ r base, DeckCap base r → BoundedFits env c (pile 0 x r) (pile 0 y r)
    a.time (base+a.cap) a.depth

noncomputable def scanCost (x : Tree) (t : ℕ) : Allowance := ⟨t,x.count+t,t⟩

noncomputable def projectCost (x : Tree) : Allowance := scanCost x (90*x.count)

noncomputable def cost2 (x y z : Tree) (a b : Allowance) : Allowance :=
  let out := Task.forest id [y,z]
  ⟨seriesClock x.count (two a.time b.time) [false,true],
    60*x.count+out.count+max a.cap b.cap+10,60*x.count+max a.depth b.depth+10⟩

noncomputable def cost3 (x y z w : Tree) (a b c : Allowance) : Allowance :=
  let out := Task.forest id [y,z,w]
  ⟨seriesClock x.count (three a.time b.time c.time) [some false,some true,none],
    60*x.count+out.count+max a.cap (max b.cap c.cap)+10,
    60*x.count+max a.depth (max b.depth c.depth)+10⟩

noncomputable def oneCost (h u v mark tags out : Tree) (am ab ap al : Allowance) : Allowance :=
  let x := Tree.fork h u
  let tagCost := joinCost (cost2 x mark u (joinCost (projectCost x) am) (projectCost x)) ab
  joinCost (cost3 x tags u v tagCost (projectCost x) ap)
    (joinCost al (projectCost (Task.forest id [out])))

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

end InterchangeROMRepair.Sweep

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

open Physical (Allowance Bank sweep)

variable {p l s a m b f : ℕ} {P G S : Dims.Tape} {D : Type}

noncomputable def lanes {T E : Type} (x y : Bank T (Fin l) E (Fin s)) (i : Bool × Fin (l*s)) (z : E) : T :=
  (if i.1 then y else x) i.2.divNat z i.2.modNat

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStars
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
  InterchangeAddress InterchangeROMAddress InterchangeBatch InterchangeSpace Space

noncomputable def spec (b a m : ℕ) := numericSpec b (a+m+a) (ranks a m)

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
  InterchangeROMRepair InterchangeSpectralFibre

noncomputable abbrev rows (x : Template.Data) := x.labels*Raw.rowCount x.m
noncomputable abbrev slots (x : Template.Data) := positions x.a x.m

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared time and peak bounds of the physical ground repair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROM

noncomputable def small (r : ℕ) (xs : List Tree) : Prop := ∀ t ∈ xs, t.count ≤ r

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableCorrection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete two-output correction on independent packed labels

The raw instruction reads both correction inputs per packed label and computes
both outputs in one physical lookup. Each coordinate is (input/output bit,
label, check row). The slot field above the row bank is the current sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

/-- Assemble the four row-major slots, repeating their action separately on
each numerical label. -/
noncomputable def checkEntry (p s m z : ℕ) (t : Raw.Tape) (u v : CheckIndex) : ℕ :=
  if u.2.1 = v.2.1 then
    Raw.atSlot t (correctSlot m z u.1 v.1) s u.2.2 v.2.2 % (p+1)
  else 0

noncomputable def checkRows (p s m z : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) :=
  oi.map fun u => ii.map fun v => checkEntry p s m z t u v

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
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

/-- Exact order of the two check blocks. Each input series may enumerate labels
and check coordinates in any order. -/
noncomputable def twoBlocks (s : Series A) : Series (Bool × A) where
  explore := s.explore.map (fun a => (false,a)) ++ s.explore.map (fun a => (true,a))
  nodup := List.nodup_append.mpr ⟨s.nodup.map (fun _ _ h => congrArg Prod.snd h),
    s.nodup.map (fun _ _ h => congrArg Prod.snd h), by simp⟩
  complete := by rintro ⟨_|_,z⟩ <;> simp [s.complete]

noncomputable def correctValue (t : Raw.Tape) (η : A → Fin m → Bool)
    (v : Bool → D → (a : A) → P a → Fin s → ZMod (p+1))
    (o : Bool) (d : D) (a : A) (j : P a) : Fin s → ZMod (p+1) :=
  let M := (Raw.decode p w s m t).correct (η a) o
  (M false).mulVec (v false d a j) + (M true).mulVec (v true d a j)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionBroadcast
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Broadcasting a numerical sign mask over packed payloads

The zipper aligns the narrow mask with one existing wide row. At each address
the inner loop consumes the original payload and copies its mask once for each
payload cell, including the empty payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters LoomRegisters Space

noncomputable def repeatBody : Cmd :=
  splitRoot 0 (fun _ => give 0 false)
    ((discard 0).join ((Prog.again 0).join ((clone 1 0 2).join (pack 0))))

noncomputable def repeatMask : Cmd :=
  splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((Prog.tie repeatBody).join (discard 1)))

/-- Transform a pair of row forests into a single row of packed tags. -/
noncomputable def amplify : Cmd := zipCommand.join (mapCommand repeatMask)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem poly_exp (D : ℕ) : ∃ A : ℕ, ∀ x : ℕ, (x+1)^D ≤ A*2^x := by
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.1 (Param.beats 1 D)
  refine ⟨t^D+2,fun x => ?_⟩
  by_cases hx : t ≤ x+1
  · have h := ht (x+1) hx
    rw [Nat.one_mul,pow_succ] at h
    rw [Nat.add_mul]
    omega
  · have h := Nat.pow_le_pow_left (show x+1 ≤ t by omega) D
    exact h.trans ((by omega : t^D ≤ t^D+2).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalRealize
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling independently proved physical leaves

A command on an input packet determines its encoded output even when its user
only supplies shape-specific correctness certificates. This lets the top-level
schedule consume the nine physical certificates directly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space InterchangeROM

variable {R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}

/-- An input and its precise output named by a single physical leaf. -/
inductive Transition (t : Spec R V U m) (half : R)
    (tag : X → Fin m → Bool) (fw bw : (X → R) → X → R) (advance : Bank R L X V → Bank R L X V)
    (wide : Bank R L X V → List Tree) (short : Bank R L X U → List Tree) : Leaf → List Tree → List Tree → Prop
  | duplicate x : Transition _ _ _ _ _ _ _ _ .duplicate (wide x) (wide x ++ wide x)
  | stage x : Transition _ _ _ _ _ _ _ _ .stage (wide x) (wide (advance x))
  | extract x y : Transition _ _ _ _ _ _ _ _ .extract (wide x ++ wide y)
      (wide y ++ (short (gather t.extract y) ++ short (gather t.extract x)))
  | forward a b : Transition _ _ _ _ _ _ _ _ .forward (short a ++ short b)
      (short (sweep fw a) ++ short (sweep fw b))
  | correct a b : Transition _ _ _ _ _ _ _ _ .correct (short a ++ short b)
      (short (applyTag t tag false a b) ++ short (applyTag t tag true a b))
  | backward a b : Transition _ _ _ _ _ _ _ _ .backward (short a ++ short b)
      (short (sweep bw a) ++ short (sweep bw b))
  | restore u v w : Transition _ _ _ _ _ _ _ _ .restore (wide u ++ (short v ++ short w))
      ((wide u ++ wide (gather t.restore w)) ++ wide (gather t.restore v))
  | copyCube u v w : Transition _ _ _ _ _ _ _ _ .copyCube ((wide u ++ wide v) ++ wide w)
      (((wide u ++ wide v) ++ wide w) ++ wide u)
  | finish u v w c : Transition _ _ _ _ _ _ _ _ .finish (((wide u ++ wide v) ++ wide w) ++ wide c)
      (wide (u - half • (c-u) - w + v))

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The recorded order of the two sign-correction blocks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Strip InterchangeROMTable

/-- Each label contributes its ground check rows consecutively. -/
noncomputable def checkSeries (l s : ℕ) : Series (Fin l × Fin s) :=
  (Series.natural (l*s)).via finProdFinEquiv.symm

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageComputeLeg
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective chart selection for all six physical movement banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame

variable {X : Type} [Primcodable X] {g : X → Frame} {v b j : X → ℕ}

noncomputable def guardRole (tag : ℕ) (out : Role) (action : Role × Move) : Role × Move :=
  if out.1 = tag then action else (out,none)

noncomputable def rankAction (g : Frame) (side : Bool) (j v b : ℕ) : Role × Move :=
  let w := (minor g (!side))[v]?.getD 0
  if b=0 then
    (if side then rankRow j v else label w, some (side,labelChart g side j w))
  else (if side then rankRow j v else rectangle j (b-1),some (side,commonChart g j (b-1)))

noncomputable def literalLeg (g : Frame) (stage : ℕ) (out : Role) : Role × Move :=
  let j := out.2.1
  let v := out.2.2.1
  let b := out.2.2.2
  match stage with
  | 0 => guardRole 1 out (label v,some (false,reserveChart g false v b))
  | 1 => guardRole 2 out (endpoint v b,some (false,localChart g false j v b))
  | 3 => guardRole 4 out (rankAction g false j v b)
  | 5 => guardRole 4 out (rankAction g true j v b)
  | 7 => guardRole 2 out (rectangle j b,some (true,localChart g true j v b))
  | 9 => guardRole 1 out (endpoint v b,some (true,reserveChart g true v b))
  | _ => (out,none)

end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def slots (x : Data) := x.a+x.m+x.a
noncomputable def ranks (x : Data) := (List.range x.m).map fun i => x.a+i
noncomputable def rows (x : Data) := Raw.rowCount x.m
noncomputable def checks (x : Data) := Raw.checkCount x.m
noncomputable def half (x : Data) := Raw.halfCode x.modulusIndex

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the packed ground components of an interchange stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- The physical row associated to every role and ground component. -/
noncomputable def blocks {A : Type} (roles : List Role) (lanes : ℕ) (x : Role → ℕ → A) : List A :=
  roles.flatMap fun r => (List.range lanes).map (x r)

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Peak space and child-call charges of the complete selected repair program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims Space InterchangeROM InterchangeAddress
  NearSquareRoot.Interchange.Template Interchange.StageScript InterchangeSpectralFibre

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

noncomputable def compiledRate (x : Data) (L : ℕ) := releaseRate x.modulusIndex (x.labels * rows x)
  (x.labels * checks x) (Sizes.pencilOrder x.m) L

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageExecute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution of the numbered sparse movement banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM CommonRegisters Space

variable {g : Frame} (r : Realization g)

noncomputable def cells (n d : ℕ) : List (r.Boundary n × Fin d) :=
  (r.order n).explore.flatMap fun a => (List.finRange d).map (Prod.mk a)

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeCoefficient
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable bounds over the finite rectangle stage

One coefficient bounds the number of ground slots at each bank boundary.
Another bounds the physical table factor at each of the five local matrix gates. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume

open InterchangeROMStage InterchangeROMStageTable LoomRegisters

/-- Number of scalar rows in a single stage bank. -/
noncomputable def slots (c : Parameters) (n : ℕ) : ℕ := (c.1.bank n).length*c.2.2.1

/-- A positive majorant computed from all twelve boundaries, including both ends. -/
noncomputable def slotMax (c : Parameters) : ℕ := (∑ n : Fin 12, slots c n.val) + 1

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeBounds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective local time and space allowances for the entire grouped stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStage InterchangeROMStageTable

/-- The coefficient bounding any intermediate packet, header included. -/
noncomputable def packetFactor (c : Parameters) := slotMax c*(2*c.2.1+2)+4

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named linear scans on bounded intermediate packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh

variable {I : Type} {V : I → ℕ} {p q r : I → Tree} {c d : Cmd}

/-- A family of serialized values fits in a constant multiple of the budget. -/
noncomputable def Small (V : I → ℕ) (p : I → Tree) : Prop := ∃ C : ℕ, ∀ i, (p i).count ≤ C*(V i+1)

/-- A named stack command on a family of bounded-size requests. -/
structure Scan (cmd : Cmd) (V : I → ℕ) (q r : I → Tree) : Prop where
  input : Small V q
  time : ∃ C : ℕ, ∀ i env, Fits.value env cmd 0 (q i) (r i) (C*(V i+1))

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameCode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear header-preserving framing around an emitted lane scanner -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.FrameCode

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode CommonRegisters GeneratorSyntax
noncomputable abbrev Cuts := List Tally

noncomputable def make (header arrangeCmd lane finish : Cmd) : Cmd :=
  (((left header).join arrangeCmd).join (left lane)).join finish

end PhysicalWalshCompile.FrameCode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLane
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective compilation of the child bank split and merge operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Lanes

open IntegerMultiplication Code KernelEffectiveFamily Filter RegisterSelect

variable {A : Type} [Codec A]

noncomputable def segment (x : List Tally × List A) := (Piecework.segment x.1 x.2).1

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.ChildLanes (cutRows)

end PhysicalWalshCompile.Lanes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrames
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective commands for opening and closing each rectangular node bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open GeneratorSyntax CommonRegisters Filter

noncomputable abbrev Flat := List Dusk.Pair
noncomputable abbrev Bank := List Flat

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One Walsh ruler generator over explicit routing parameters

Arity, batch width, both slot ordinals and reserve degree arrive on the tape
beside the node descriptor. Binary magnitudes use short words. Tally expansion
is charged separately at the size of its output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode Space

noncomputable abbrev Params := Tally × Tally × Tally × Tally × Tally

noncomputable def params (A W i j D : ℕ) : Params := (tally A,tally W,tally i,tally j,tally D)

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for composable flat Walsh routing passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

structure Kit where
  save : Cmd
  swap : Cmd
  erase : Cmd

/-- Keep the descriptor parked during the first pass and prepend it again
before the next call. The accumulator is always one ordered row. -/
noncomputable def Kit.chain (K : Kit) (c d : Cmd) := (((K.save.join (left c)).join K.swap).join d)

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supplying a generated local header to an ordered Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapStage

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

noncomputable def retain (z : Tree × Tree) := (z,z.1)

structure Frame where
  keep : Cmd
  swap : Cmd

end PhysicalWalshCompileSwapStage

end NearSquareRoot
end Computability
end OAI
end


