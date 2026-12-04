-- Prove2me | Definitions.hex_20.hex_8c.Def_OAIQ684N016
-- name    : OAIQ684N016
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:28:33.387875+00:00
-- url     : https://prove2.me/theorems/208c820e-08dd-5cf4-a8ad-5dbdb76d6ef6
-- title:
--   Definitions bundle OAIQ684N016 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 595 declarations of OpenAI's Lean: 411 definitions, 13 inductive types or structures, 2 instances and 169 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.ChunkPhases.collectPair`, `OAI.Computability.NearSquareRoot.ChunkPhases.preparePair`, `OAI.Computability.NearSquareRoot.ChunkPhases.tag`, `OAI.Computability.NearSquareRoot.ChunkPhases.unwrap`, `OAI.Computability.NearSquareRoot.ChunkTask.RawInput`, `OAI.Computability.NearSquareRoot.ChunkTask.Working`, `OAI.Computability.NearSquareRoot.ChunkTask.buildCursor`, `OAI.Computability.NearSquareRoot.ChunkTask.prepare`, `OAI.Computability.NearSquareRoot.FixedLayer.sweepCmd`, `OAI.Computability.NearSquareRoot.FixedLayerTickets.chronological`, `OAI.Computability.NearSquareRoot.FixedPoint.compactPacket`, `OAI.Computability.NearSquareRoot.FixedPoint.multiplyCoefficient`, `OAI.Computability.NearSquareRoot.FixedPoint.occupiedRecords`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseOutput`, `OAI.Computability.NearSquareRoot.FixedPoint.sqrtRecordWord`, `OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow`, `OAI.Computability.NearSquareRoot.FlatWalshNode.block`, `OAI.Computability.NearSquareRoot.FlatWalshNode.idealRow`, `OAI.Computability.NearSquareRoot.Generator.CompleteRows.finish`, `OAI.Computability.NearSquareRoot.Generator.EffectiveRows.copyingMoves`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Adapts`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Index`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Ports.bank`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Ports.source`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.Comparisons`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.Completes`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.code`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.start`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.copyIndex`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.copyRule`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.dataIndex`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.finalCfg`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.indexedSource`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.initial`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.packed`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.pipelineIndex`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.pipelineRule`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.rule`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.unaryTapes` and 384 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeBitLetter`, `NearSquareRoot_FixedLayerEffectiveSweep`, `NearSquareRoot_FixedLayerTickets`, `NearSquareRoot_InterchangeCalls`, `NearSquareRoot_InterchangeFrame`, `NearSquareRoot_InterchangeOpcodeCodec`, `NearSquareRoot_InterchangePivotBatch`, `NearSquareRoot_InterchangeROMAddress`, `NearSquareRoot_InterchangeROMAddressBank`, `NearSquareRoot_InterchangeROMAddressCommand`, `NearSquareRoot_InterchangeROMAddressDescriptor`, `NearSquareRoot_InterchangeROMAddressMirror`, `NearSquareRoot_InterchangeROMAddressMirrorCompile`, `NearSquareRoot_InterchangeROMBankCarve`, `NearSquareRoot_InterchangeROMBankCompose`, `NearSquareRoot_InterchangeROMBankOpen`, `NearSquareRoot_InterchangeROMBankPack`, `NearSquareRoot_InterchangeROMBankReindex`, `NearSquareRoot_InterchangeROMBankUnpad`, `NearSquareRoot_InterchangeROMBankWires`, `NearSquareRoot_InterchangeROMColorBatch`, `NearSquareRoot_InterchangeROMLeafMasksBank`, `NearSquareRoot_InterchangeROMLeafMasksShape`, `NearSquareRoot_InterchangeROMLegalWord`, `NearSquareRoot_InterchangeROMOuterNative`, `NearSquareRoot_InterchangeROMOuterRulersCommand`, `NearSquareRoot_InterchangeROMRecursion`, `NearSquareRoot_InterchangeROMRecursionOpen`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrection`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCanonical`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCost`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionLeaf`, `NearSquareRoot_InterchangeROMRepairPhysicalCorrectionSelected`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalActual`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalBank`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalCost`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalLift`, `NearSquareRoot_InterchangeROMRepairPhysicalMask`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskBank`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskClock`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskCompile`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskEmit`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedCaseRelease`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBroadcast`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepCost`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepPriceHeader`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepTable`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepTableLanes`, `NearSquareRoot_InterchangeROMRepairStage`, `NearSquareRoot_InterchangeROMStageTableCoverage`, `NearSquareRoot_InterchangeROMStageTablePhysical`, `NearSquareRoot_InterchangeROMStageVerifyTemplate`, `NearSquareRoot_InterchangeROMStageVerifyTrajectory`, `NearSquareRoot_InterchangeROMStageVolume`, `NearSquareRoot_InterchangeROMStageVolumeBounds`, `NearSquareRoot_InterchangeROMStageVolumeCoefficient`, `NearSquareRoot_InterchangeROMTableArithmetic`, `NearSquareRoot_InterchangeROMTableCorrection`, `NearSquareRoot_InterchangeROMTableMask`, `NearSquareRoot_InterchangeROMTableMaskRows`, `NearSquareRoot_InterchangeROMTableSpelling`, `NearSquareRoot_InterchangeROMTableTagged`, `NearSquareRoot_InterchangeROMWordLedger`, `NearSquareRoot_InterchangeRequestBody`, `NearSquareRoot_InterchangeSpectralFibre`, `NearSquareRoot_InterchangeSpectralHeaders`, `NearSquareRoot_InterchangeSpectralMask`, `NearSquareRoot_InterchangeSpectralRequest`, `NearSquareRoot_InterchangeVerifiedAtlas`, `NearSquareRoot_KernelEffectiveMixBankPacket`, `NearSquareRoot_KernelEffectiveMixBankRoute`, `NearSquareRoot_KernelPassMix`, `NearSquareRoot_KernelPassMixError`, `NearSquareRoot_KernelScaleBank`, `NearSquareRoot_KernelSelectorAlign`, `NearSquareRoot_PhysicalWalshBaseField`, `NearSquareRoot_PhysicalWalshBaseNorm`, `NearSquareRoot_PhysicalWalshChildAdapter`, `NearSquareRoot_PhysicalWalshCompileChildHeader`, `NearSquareRoot_PhysicalWalshCompileChildLiteral`, `NearSquareRoot_PhysicalWalshCompileChildRun`, `NearSquareRoot_PhysicalWalshCompileElementaryRaw`, `NearSquareRoot_PhysicalWalshCompileElementaryRelease`, `NearSquareRoot_PhysicalWalshCompileEntry`, `NearSquareRoot_PhysicalWalshCompileFrameCode`, `NearSquareRoot_PhysicalWalshCompileFrameHeader`, `NearSquareRoot_PhysicalWalshCompileFrames`, `NearSquareRoot_PhysicalWalshCompileInteriorFrame`, `NearSquareRoot_PhysicalWalshCompileInteriorHeaderRaw`, `NearSquareRoot_PhysicalWalshCompileLowWalk`, `NearSquareRoot_PhysicalWalshCompileSwapCodec`, `NearSquareRoot_PhysicalWalshCompileSwapPadded`, `NearSquareRoot_PhysicalWalshCompileSwapStage`, `NearSquareRoot_PhysicalWalshCompileXorRoute`, `NearSquareRoot_PhysicalWalshCompileXorRouteParam`, `NearSquareRoot_PhysicalWalshCompileXorSelect`, `NearSquareRoot_PhysicalWalshCompileXorSwap`, `NearSquareRoot_PhysicalWalshEffectiveHeaders`, `NearSquareRoot_PhysicalWalshElementaryIndex`, `NearSquareRoot_PhysicalWalshElementarySchedule`, `NearSquareRoot_PhysicalWalshFrontSelector`, `NearSquareRoot_PhysicalWalshGrid`, `NearSquareRoot_PhysicalWalshGridMixNorm`, `NearSquareRoot_PhysicalWalshGridScaleNorm`, `NearSquareRoot_PhysicalWalshGroupedFixed`, `NearSquareRoot_PhysicalWalshMint`, `NearSquareRoot_PhysicalWalshNode`, `NearSquareRoot_PhysicalWalshNodeBase`, `NearSquareRoot_PhysicalWalshNodeBaseNorm`, `NearSquareRoot_PhysicalWalshNodeEntry`, `NearSquareRoot_PhysicalWalshNodeHeader`, `NearSquareRoot_PhysicalWalshNodeIO`, `NearSquareRoot_PhysicalWalshNodeRate`, `NearSquareRoot_PhysicalWalshNodeRouteIO`, `NearSquareRoot_PhysicalWalshNodeSpec`, `NearSquareRoot_PhysicalWalshOdd`, `NearSquareRoot_PhysicalWalshOddCoordinates`, `NearSquareRoot_PhysicalWalshPacked`, `NearSquareRoot_PhysicalWalshPadding`, `NearSquareRoot_PhysicalWalshPaddingCommand`, `NearSquareRoot_PhysicalWalshParamHeader`, `NearSquareRoot_PhysicalWalshRowFusion`, `NearSquareRoot_PhysicalWalshSwapCodec`, `NearSquareRoot_PhysicalWalshSwapGeometry`, `NearSquareRoot_PhysicalWalshSwapPrefixCommand`, `NearSquareRoot_PhysicalWalshSwapStage`, `NearSquareRoot_PhysicalWalshXorCodecCommand`, `NearSquareRoot_PhysicalWalshXorForest`, `NearSquareRoot_PhysicalWalshXorForestCommand`, `NearSquareRoot_PhysicalWalshXorFrameCommand`, `NearSquareRoot_PhysicalWalshXorGate`, `NearSquareRoot_PhysicalWalshXorSweep`, `NearSquareRoot_PhysicalWalshXorWindow`, `NearSquareRoot_PrecisionFlatWalshKernel`, `NearSquareRoot_PrecisionFlatWalshKernelAddress`, `NearSquareRoot_PrecisionFlatWalshNodeIdeal`, `NearSquareRoot_PrecisionGridQuantization`, `NearSquareRoot_PrecisionMaskPacket`, `NearSquareRoot_PrecisionMixed`, `NearSquareRoot_PrecisionMixedPass`, `NearSquareRoot_PrecisionNodeChild`, `NearSquareRoot_PrecisionPairRealization`, `NearSquareRoot_PrecisionPieceEstimate`, `NearSquareRoot_PrecisionPieceTrajectory`, `NearSquareRoot_PrecisionPlacedSlot`, `NearSquareRoot_PrecisionPlan`, `NearSquareRoot_PrecisionPlanNode`, `NearSquareRoot_PrecisionSlotTable`, `NearSquareRoot_ScheduleChunkPhases`, `NearSquareRoot_ScheduleChunkSetup`, `NearSquareRoot_ScheduleGeneratorCandidate`, `NearSquareRoot_ScheduleGeneratorIndexed`, `NearSquareRoot_ScheduleGeneratorInputRun`, `NearSquareRoot_ScheduleGeneratorROMPipeline`, `NearSquareRoot_ScheduleGeneratorRace`, `NearSquareRoot_ScheduleGeneratorStagingOutput`, `NearSquareRoot_ScheduleGeneratorSyntaxCompleteEffective`, `NearSquareRoot_ScheduleGeneratorSyntaxDigitRun`, `NearSquareRoot_ScheduleInterpreterInit`, `NearSquareRoot_ScheduleInterpreterOutput`, `NearSquareRoot_ScheduleInterpreterSlotBackground`, `NearSquareRoot_ScheduleInterpreterSlotBootstrap`, `NearSquareRoot_ScheduleInterpreterSlotDriver`, `NearSquareRoot_ScheduleInterpreterSlotInitial`, `NearSquareRoot_ScheduleInterpreterSlotLayout`, `NearSquareRoot_ScheduleInterpreterSlotPreparation`, `NearSquareRoot_ScheduleInterpreterSlotScaledDriver`, `NearSquareRoot_ScheduleInterpreterSlots`, `NearSquareRoot_ScheduleRegisterLoomAligned`, `NearSquareRoot_ScheduleRegisterTable`, `NearSquareRoot_ScheduleRegisterTagCoded`, `NearSquareRoot_ScheduleRegisterTagCodedArithmetic`, `NearSquareRoot_ScheduleRegisterTagCodedEffective`, `NearSquareRoot_ScheduleRegisterTagCodedSpell`, `NearSquareRoot_ScheduleRegisterTagProgram`, `NearSquareRoot_ScheduleStagingCall`, `NearSquareRoot_ScheduleStagingFamily`, `NearSquareRoot_ScheduleStagingOffer`, `NearSquareRoot_ScheduleStagingPhases`, `NearSquareRoot_ScheduleStagingPorts`, `NearSquareRoot_ScheduleStagingPublish`, `NearSquareRoot_ScheduleStagingReset`, `NearSquareRoot_ScheduleStagingSource`, `NearSquareRoot_SynchronizedAssembly`, `NearSquareRoot_SynchronizedAxisProgram`, `NearSquareRoot_SynchronizedBatchSlotProduct`, `NearSquareRoot_SynchronizedBatchSlots`, `NearSquareRoot_SynchronizedBatchWord`, `NearSquareRoot_SynchronizedBoxPlanDepth`, `NearSquareRoot_SynchronizedChronologicalBox`, `NearSquareRoot_SynchronizedControlledWalsh`, `NearSquareRoot_SynchronizedFixedFields`, `NearSquareRoot_SynchronizedInternalRouting`, `NearSquareRoot_SynchronizedLowerProgram`, `NearSquareRoot_SynchronizedPermutationBudgetDispatch`, `NearSquareRoot_SynchronizedRadix`, `NearSquareRoot_SynchronizedRadixLayers`, `NearSquareRoot_SynchronizedRecovery`, `NearSquareRoot_SynchronizedScheduleSemantics`, `NearSquareRoot_SynchronizedScheduleStages`, `NearSquareRoot_SynchronizedSelectedMask`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N005`, `OAIQ684N006`, `OAIQ684N007`, `OAIQ684N008`, `OAIQ684N009` and `OAIQ684N010` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N020` and `OAIQ684N021`; the statements `OAI_Computability_NearSquareRoot_GeneratorInputRun_Programs_uniformMultiplicationSpec`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684` and `OAI_Computability_NearSquareRoot_Generator_Phase_computable_packed_q684`; the proofs of `OAI_Computability_NearSquareRoot_GeneratorInputRun_Programs_uniformMultiplicationSpec`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684`, `OAI_Computability_NearSquareRoot_Generator_ExpandRows_oneHot_family_q684` and `OAI_Computability_NearSquareRoot_Generator_Phase_computable_packed_q684`.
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
import Definitions.hex_dc.hex_68.Def_OAIQ684N005
import Definitions.hex_93.hex_de.Def_OAIQ684N006
import Definitions.hex_1e.hex_49.Def_OAIQ684N007
import Definitions.hex_a5.hex_b2.Def_OAIQ684N008
import Definitions.hex_cf.hex_95.Def_OAIQ684N009
import Definitions.hex_93.hex_06.Def_OAIQ684N010

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeBitLetter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable instance instDecidableEqBitRecord (b : ℕ) (c : Option (Fin b)) : DecidableEq (BitRecord b c) := by
  cases c <;> dsimp only [BitRecord, BitLetter] <;> infer_instance

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecovery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Padded operand array in the Euclidean norm. -/
noncomputable def paddedArray (f : Box a → ℂ) : EuclideanSpace ℂ (PaddedBox a b) :=
  toLp 2 (zeroExtend (fun i => Fin (b i)) f)

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the occupied coefficients from a padded result tape

The command reconstructs the validity mask from the address-width ruler,
then scans it beside the inverse-CRT output. Padding cells may contain arbitrary
rounded data. Only positions marked valid become inputs to coefficient recovery.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Contents of the occupied slots after an inverse CRT arrangement, in rank order. -/
noncomputable def occupiedRecords {k w l : ℕ} {box : List (ℕ × ℕ)} (hv : BoxShape.Valid k l box)
    (v : Fin (2^k) → Dusk.Grain w) : Fin (boxVolume box) → Dusk.Grain w :=
  letI := BoxFin.modulus_neZero hv
  v ∘ BoxFin.digitSlot hv

noncomputable def compactPacket
    (i : List Bool × Tally × Tally × Tally × List Dusk.Pair) :
    Tally × Tally × Tally × List Dusk.Pair :=
  (i.2.1, i.2.2.1, i.2.2.2.1,
    BoxMaskedRecords.compress ([], []) (i.1, i.2.2.2.2))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplying a data record by a guarded phase coefficient

Input and coefficient may have different fractional precisions and signed
widths. The P192 command drops the coefficient's fractional bits after the
full signed product and writes the result at the original data width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

noncomputable def multiplyCoefficient {wd wc : ℕ} (pc : ℕ) (x : Dusk.Grain wd) (c : Dusk.Grain wc) :
    Dusk.Grain wd := Grid.launch (x, Code.tally pc, Dusk.mark c)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantizing rational complex coefficients for the signed P192 record format

The source of a table entry is a pair of rationals, so component quantization is
executable even for a table prepared by a sequence approximation to a root of unity.
The separate comparison with the target coefficient accounts for that approximation.
For the final convolution scale, an encoded integer square-root program constructs
the signed record directly and incurs polynomial setup cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- P192 setup procedure on unary precisions `(p,w)` and the binary box size. -/
noncomputable def sqrtRecordWord (x : Tally × Tally × Word) : Dusk.Pair :=
  encodeNumeratorWord (x.2.1, sqrtNumeratorWord (x.1, x.2.2))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAssembly
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.routingCode_length _root_.OAI.Computability.NearSquareRoot.SynchronizedLayers.ScheduleProgram.readBlock_serialize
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

noncomputable section

omit [∀ i, Fintype (A i)] [∀ i, Fintype (S i)] in
theorem slot_shape (address : ∀ i, A i ≃ Fin 2 × S i) (l : LocalScheduleLayer A) :
    GlobalStage address (tensorMatrix (localMatrix address l)) := by
  classical
  cases hk : l.slot with
  | permutation =>
    let p (i : ι) := permutationOrId (l.action i)
    have hm (i : ι) : localMatrix address l i = (p i).toPEquiv.toMatrix := by
      cases ha : l.action i with
      | none =>
        simp [localMatrix, applyLayer, p, permutationOrId, ha]
      | some op =>
        have h := (l.compatible i op ha).trans hk
        cases op <;> simp_all [localMatrix, applyLayer, p, permutationOrId, Slot.kind, Slot.matrix]
    rw [funext hm, tensorMatrix_blockPerm]
    exact .permutation p
  | diagonal =>
    let d (i : ι) := phaseOrOne (l.action i)
    have hm (i : ι) : localMatrix address l i = diagonal (d i) := by
      cases ha : l.action i with
      | none => simp [localMatrix, applyLayer, d, phaseOrOne, ha]
      | some op =>
        have h := (l.compatible i op ha).trans hk
        cases op <;> simp_all [localMatrix, applyLayer, d, phaseOrOne, Slot.kind, Slot.matrix]
    rw [funext hm, tensorMatrix_diagonal]
    exact .diagonal d fun i x => phaseOrOne_norm _ x
  | walsh =>
    let active := Finset.univ.filter fun i => (l.action i).isSome
    have hm (i : ι) : localMatrix address l i = SynchronizedSelected.block active address i := by
      cases ha : l.action i with
      | none =>
        simp [localMatrix, applyLayer, active, ha, SynchronizedSelected.block]
      | some op =>
        have h := (l.compatible i op ha).trans hk
        cases op <;> simp_all [localMatrix, applyLayer, active, Slot.kind, Slot.matrix,
          SynchronizedSelected.block]
        rfl
    rw [funext hm]
    exact .walsh active

omit [∀ i, Fintype (A i)] [∀ i, Fintype (S i)] in
/-- Tensor the optional local operations in a single compatible slot. -/
theorem GlobalStage.of_layer (address : ∀ i, A i ≃ Fin 2 × S i)
    (l : Layer (fun i => Slot (A i)) (fun _ op => op.kind)) :
    GlobalStage address
      (tensorMatrix (applyLayer (fun _ op => op.kind) (fun i => Slot.matrix (address i)) l)) :=
  slot_shape address l

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instDecidablePredCoefficientsGood _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord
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

/-- The bit operation in P192, after normalization, is a whole matching of
Walsh pairs routed to one designated bit. -/
theorem normalized_butterfly (i : Fin k) :
    (w : ℂ) • headH i =
      (blockDiagonal (fun _ : {j : Fin k // j ≠ i} → Fin 2 => walsh)).submatrix
        (splitBit i) (splitBit i) := by
  ext x y
  rw [submatrix_apply, blockDiagonal_apply]
  change (w : ℂ) * (if E i x y then Walsh.F (x i) (y i) else 0) =
    if ((splitBit i x).2 = (splitBit i y).2) then walsh (x i) (y i) else 0
  have he : E i x y = true ↔ (splitBit i x).2 = (splitBit i y).2 := by
    simp only [E, decide_eq_true_eq]
    exact ⟨fun h => funext fun j => h j.val j.property,
      fun h j hj => congrFun h ⟨j, hj⟩⟩
  by_cases h : E i x y = true
  · simp only [ite_eq_left h, ite_eq_left (he.mp h)]
    exact walsh_entry _ _
  · simp only [ite_eq_right h, ite_eq_right (mt he.mpr h), mul_zero]

noncomputable def eval (q : ℤ) : Gate k → Mb k
  | .twiddle i => diagonal (frequency q i)
  | .butterfly i => (w : ℂ) • headH i

theorem word_semantics (q : ℤ) (l : List (Fin k)) :
    ((word l).map (eval q)).prod = ((w : ℂ) ^ l.length) • play q l := by
  induction l with
  | nil => simp [word, play]
  | cons i l ih =>
    simp only [word, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih, eval, List.length_cons, pow_succ]
    simp only [play, List.foldr_cons, layer, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm (w : ℂ)]

/-- Entries after the radix word and the bit reversal are precisely the
positive-sign normalized dyadic Fourier entries. -/
theorem matrix_entry (x y : Face k) :
    (((word (layers k)).map (eval 1)).prod) (refl_ x) y =
      normalizedFourier (2 ^ k) (localE k x) (localE k y) := by
  rw [word_semantics, persist 1 (by decide)]
  simp only [layers, List.length_ofFn, normalize_pow, Matrix.smul_apply, smul_eq_mul,
    lineF, Matrix.of_apply, shine]
  unfold normalizedFourier Axon.R Fourier.phase Fourier.cis phase
  congr 2
  change _ = (↑((bold x : ℝ) * bold y / ↑(2 ^ k : ℕ)) : ℂ) * (2 * Real.pi * Complex.I)
  push_cast
  ring

end

end ShortFourier.Radix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized power-of-two Fourier axis as a word of synchronized primitive layers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication IntegerMultiplication.Axon Matrix SynchronizedPair

noncomputable section

/-- Exact normalized butterfly or twiddle action on the array in integer address order. -/
noncomputable def radixGateMatrix (k : ℕ) (g : Radix.Gate k) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  reindexRingEquiv ℂ (localE k) (Radix.eval 1 g)

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the short-axis circuit on fixed tapes

The input is a unary radix exponent. The fixed stack program constructs the
actual instruction word, including each adjoint and all 64 repetitions. The
released finite-tape machine writes the whole encoded instruction stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication IntegerMultiplication.Code

theorem repeat_length (n : ℕ) (w : List Inst) :
    (List.replicate n w).flatten.length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, Nat.succ_mul, ih, Nat.add_comm]

/-- Exact number of instructions, counting the adjoints and both reflection words. -/
theorem restored_length (k : Tally) : (restored k).length = 1032 * k.length + 1549 := by
  have hr : (radix k).length = 1 + 2 * k.length := by
    simp [radix, List.length_flatMap, Nat.mul_comm, List.sum_replicate]
    omega
  simp only [restored, amplify, reflections, dilate, adj, List.length_append, List.length_map,
    List.length_reverse, List.length_cons, List.length_nil, repeat_length, hr]
  omega

noncomputable def FieldsBounded (k : ℕ) (w : List Inst) : Prop :=
  ∀ i ∈ w, i.1.length ≤ 9 ∧ i.2.1.length ≤ k

theorem FieldsBounded.append {k : ℕ} {w v : List Inst} (hw : FieldsBounded k w)
    (hv : FieldsBounded k v) : FieldsBounded k (w ++ v) :=
  fun i hi => (List.mem_append.mp hi).elim (hw i) (hv i)

theorem FieldsBounded.adj {k : ℕ} {w : List Inst} (hw : FieldsBounded k w) :
    FieldsBounded k (AxisWord.adj w) := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  exact hw x (List.mem_reverse.mp hx)

theorem FieldsBounded.repeat {k : ℕ} {w : List Inst} (hw : FieldsBounded k w)
    (n : ℕ) : FieldsBounded k (List.replicate n w).flatten := by
  intro i hi
  obtain ⟨v, hv, hi⟩ := List.mem_flatten.mp hi
  exact hw i ((List.eq_of_mem_replicate hv) ▸ hi)

theorem bounded_const (k tag : ℕ) (ht : tag ≤ 9) : FieldsBounded k [inst tag] := by
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  simp [inst, ht]

theorem bounded_radix (k : Tally) : FieldsBounded k.length (radix k) := by
  intro i hi
  rw [radix, List.mem_cons] at hi
  rcases hi with rfl | hi
  · simp [inst]
  obtain ⟨t, ht, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ht)
  have hp := p.isLt.le
  rcases List.mem_cons.mp hi with rfl | hi
  · simp [inst, hp]
  · obtain rfl := List.mem_singleton.mp hi
    simp [inst, hp]

theorem bounded_restored (k : Tally) : FieldsBounded k.length (restored k) := by
  have r := bounded_radix k
  have d : FieldsBounded k.length (dilate k) :=
    ((((bounded_const _ _ (by decide)).append r.adj).append (bounded_const _ _ (by decide))).append r).append
      (bounded_const _ _ (by decide))
  have v : FieldsBounded k.length (reflections k) :=
    ((d.append (bounded_const _ _ (by decide))).append d.adj).append (bounded_const _ _ (by decide))
  have b : FieldsBounded k.length (amplify k) := (v.repeat 64).append d
  exact ((((bounded_const _ _ (by decide)).append b.adj).append (bounded_const _ _ (by decide))).append b).append
    (bounded_const _ _ (by decide))

/-- Every emitted opcode is one of the ten local instructions, and its unary argument
is at most the supplied radix exponent. -/
theorem restored_fieldsBounded (k : Tally) (x : Inst) (hx : x ∈ restored k) :
    x.1.length ≤ 9 ∧ x.2.1.length ≤ k.length :=
  bounded_restored k x hx

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLowerProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem loweredRestored_length_le (k : Tally) :
    (loweredRestored k).length ≤ 6 * (1032 * k.length + 1549) := by
  rw [← restored_length]
  apply flatMap_length_le
  intro x
  unfold lowerInst
  split_ifs <;> simp [threeRounds, adj]

theorem fixedWord_length_le (k : Tally) :
    (fixedWord k).length ≤ 18 * (1032 * k.length + 1549) := by
  have h : (fixedWord k).length ≤ 3 * (loweredRestored k).length := by
    apply flatMap_length_le
    intro x
    unfold fixedInst
    split_ifs <;> simp [adj]
  exact h.trans (by have := loweredRestored_length_le k; omega)

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put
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

/-- Each operation has an axis and a batch tag. The fifteen tags per axis do
not increase the logarithmic dependence on the radix length. -/
theorem typed_length_le {m : ℕ} (k : Fin m → ℕ) {L : ℕ} (hk : ∀ i, k i ≤ L) :
    (typed k).length ≤ m * (15 * (18 * (1032 * L + 1549))) := by
  let C := 18 * (1032 * L + 1549)
  have hb (i : Fin m) : (fixedWord (tally (k i))).length ≤ C := by
    apply (fixedWord_length_le _).trans
    simp only [tally_length, C]
    gcongr
    exact hk i
  unfold typed
  have h := flatMap_bound (List.finRange m) (fun i => (List.finRange 15).flatMap
    (fun j => (fixedWord (tally (k i))).map (fun x => (i,j,x)))) (15 * C) (by
    intro i _
    simpa using flatMap_bound (List.finRange 15) (fun j => (fixedWord (tally (k i))).map
      (fun x => (i,j,x))) C (fun _ _ => by simpa using hb i))
  simpa using h

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchSlots
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical opcode expansion of a borrowed-batch Walsh instruction

Microinstructions 1 through 8 route the active pairs, alternate the three
fixed-bit Walsh operations with three diagonal tables, and undo the route.
A directly placed phase or permutation has microinstruction number zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code SynchronizedLayers
open SynchronizedLayers.ScheduleProgram

theorem lower_length_le (z : Descriptor) : (lower z).length ≤ 8 := by
  unfold lower
  split <;> simp [microcode]

theorem localSlots_length_le (w : List Descriptor) : (localSlots w).length ≤ 8 * w.length := by
  induction w with
  | nil => simp [localSlots]
  | cons x xs ih =>
    simpa [localSlots, Nat.mul_succ, Nat.add_comm] using Nat.add_le_add (lower_length_le x) ih

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semantics of serialized synchronized stages

For local words of different lengths, a row records an idle exactly at the
coordinates where the corresponding abstract layer has no operation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type} {n : ℕ} (kind : X → Kind)

/-- Interpreting the serialized rows with the given local gates computes
the tensor product of the original local circuits. -/
theorem plan_tensor {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Type*} [CommSemiring R] (eval : ∀ i, X → Matrix (A i) (A i) R)
    (w : Fin n → List X) {D : ℕ} (hd : ∀ i, (w i).length ≤ D) :
    ((plan kind (List.ofFn w,tally D)).map (fun r => SynchronizedPadding.tensorMatrix
      (fun i => ((readBlock r i.val).map (eval i)).getD 1))).prod =
        SynchronizedPadding.tensorMatrix (fun i => ((w i).map (eval i)).prod) := by
  rw [plan_eq_schedule, List.map_map]
  have h (s : Layer (fun _ : Fin n => X) (fun _ => kind)) :
      (fun i : Fin n => ((readBlock (serialize kind s) i.val).map (eval i)).getD 1) =
        applyLayer (fun _ => kind) eval s := by
    funext i
    rw [readBlock_serialize]
    rfl
  simp only [Function.comp_def, h]
  exact schedule_tensor (fun _ => kind) eval w hd

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPlanDepth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem plan_length {X : Type} (kind : X → SynchronizedLayers.Kind)
    (w : List (List X)) (d : Tally) :
    (plan kind (w,d)).length = 3 * d.length := by
  rw [plan, List.length_flatMap]
  change ((Iter.lineup d).map (fun _ => 3)).sum = 3 * d.length
  simp [List.map_const', List.sum_replicate, Nat.mul_comm]

theorem boxPlan_length (u : Tally) : (boxPlan u).length = 3 * boxDepth u.length := by
  unfold boxPlan
  rw [plan_length, tally_length]

theorem directedPlan_length (inv : Bool) (k : ℕ) :
    (directedPlan (inv,tally k)).length = 3 * boxDepth k := by
  unfold directedPlan
  rw [orientRows_length, boxPlan_length, tally_length]

theorem local_length_le {k : ℕ} (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (j : Fin ((CoprimeBox.box k).length/4)) :
    (localSlots (block (List.ofFn fun i : Fin (count j) =>
      tally (paddedLog (BoxFin.modulus (CoprimeBox.box k) (axis j i)))))).length ≤ boxDepth k := by
  let a := BoxFin.modulus (CoprimeBox.box k)
  let K := fun i : Fin (count j) => paddedLog (a (axis j i))
  have hk (i : Fin (count j)) : K i ≤ BoxScale.width k + 1 := by
    let t := axis j i
    have hb := h.axisBounds _ (List.get_mem (CoprimeBox.box k) t)
    have hm : Nat.clog 2 (a t) ≤ ((CoprimeBox.box k).get t).1 :=
      Nat.clog_le_of_le_pow hb.2.2.2
    exact (paddedLog_le _).trans (Nat.add_le_add_right (hm.trans hb.2.1) 1)
  apply (localSlots_length_le _).trans
  rw [block_eq_typed, List.length_map]
  apply Nat.mul_le_mul_left 8
  exact (typed_length_le K hk).trans (Nat.mul_le_mul_right _ (count_bounds j).2)

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerTickets
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological physical stage headers for the synchronized transform

The direction and matrix-list index address the finite schedule. Its rows act
on a column vector in reverse order. Each header also carries the kind of the
selected row, so the dispatcher can enter the appropriate physical subroutine.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayerTickets

open IntegerMultiplication Code ShortFourier.BatchWord
open SynchronizedLayers.ScheduleProgram

noncomputable def chronological (p : Key) : List Ticket :=
  (Iter.lineup (ruler (directedPlan p))).reverse.map (fun t => header (p,t))

theorem chronological_length (p : Key) : (chronological p).length = (directedPlan p).length := by
  simp [chronological]

theorem chronological_at (p : Key) (j : Fin (directedPlan p).length) :
    (chronological p)[j.val]'(by rw [chronological_length]; exact j.isLt) =
      header (p,tally ((directedPlan p).length-1-j.val)) := by
  simp [chronological, Iter.lineup, List.getElem_reverse]

end FixedLayerTickets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSelectorAlign
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Aligning the address slots of a binary template

The arity is fixed before compiling the P192 stack program. Each slot is a
delimited stream, and all slots have the same variable length. Successive
zippers turn these streams into a single stream of columns. The programs
also run in reverse and leave parked stack data untouched.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelSelectorAlign

open IntegerMultiplication.Code

noncomputable instance columnFinite : (n : ℕ) → FiniteState (Column n)
  | 0 => inferInstanceAs (FiniteState Bool)
  | n+1 =>
    letI := columnFinite n
    inferInstanceAs (FiniteState (Bool × Column n))

end KernelSelectorAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal chronological Fourier sweep for a supplied row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate ProductRecovery DigitPacking
open FixedPoint FixedLayerTickets ShortFourier.BatchWord GeneratorSyntax CommonRegisters
open EffectiveBoundedTask

noncomputable def sweepCmd (row : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie (Task.sweepBody row)))

end FixedLayer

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

theorem source_radix (k w b s : ℕ) (hk : k ∈ Rack (field b w) s) : k = b := by
  rw [rack_eq] at hk
  generalize s * w = a at hk
  induction a with
  | zero => exact False.elim (List.not_mem_nil hk)
  | succ a ih => exact (List.mem_cons.mp hk).elim id ih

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

noncomputable abbrev middle := threads (line b f) ord
noncomputable abbrev piece := Board (field b h) (middle ord b f) (field b t)

/-- The same ordered bits occupy the whole radix word, at arbitrary width. -/
noncomputable def pack : Adopt (piece ord b h f t) (line b (width (n:=n) h f t)) := by
  have hmid : Nonempty (Adopt (middle ord b f) (line b (n*f))) := by
    unfold line
    rw [← rack_eq]
    exact ⟨undye (line b f) ord (Adopt.same _)⟩
  let low := ((Classical.choice hmid).split (Adopt.same (line b t))).thenDo
    (fPlus b (n*f) t)
  exact ((Adopt.same (line b h)).split low).thenDo (fPlus _ _ _)

variable (P G B : Dims.Tape)
noncomputable abbrev expanded := Path P (piece ord b h f t) G (piece ord b h f t) B
noncomputable abbrev address := SpanKey P G B (value (J:=J) b h f t)

noncomputable def parent :
    Adopt (expanded ord b h f t P G B) (stock b P G B (width (n:=n) h f t)) :=
  let u := pack ord b h f t
  (Adopt.same _).split (u.split ((Adopt.same _).split (u.split (Adopt.same _))))

/-- The two equal-width collections are the middle of the expanded fields.
The outer address and all leading/trailing coordinates join the spectators. -/
noncomputable def axis :
    Axis (expanded ord b h f t P G B) (pre b h P) (middle ord b f)
      (gap b h t G) (middle ord b f) (post b t B) :=
  let slot : Slot (piece ord b h f t) (field b h) (middle ord b f) (field b t) :=
    ⟨Adopt.same _⟩
  let right := (slot.exit (Adopt.same (layout B))).enter (Adopt.same (layout G))
  (Axis.both slot right).enter (Adopt.same (layout P))

noncomputable def leading (z : address (J:=J) b h f t P G B) : address (J:=J) b h f t P G B :=
  (z.1,(z.2.2.2.1.1,z.2.1.2),z.2.2.1,(z.2.1.1,z.2.2.2.1.2),z.2.2.2.2)

noncomputable def center (z : address (J:=J) b h f t P G B) : address (J:=J) b h f t P G B :=
  (z.1,(z.2.1.1,z.2.2.2.1.2.1,z.2.1.2.2),z.2.2.1,
    (z.2.2.2.1.1,z.2.1.2.1,z.2.2.2.1.2.2),z.2.2.2.2)

noncomputable def trailing (z : address (J:=J) b h f t P G B) : address (J:=J) b h f t P G B :=
  (z.1,(z.2.1.1,z.2.1.2.1,z.2.2.2.1.2.2),z.2.2.1,
    (z.2.2.2.1.1,z.2.2.2.1.2.1,z.2.1.2.2),z.2.2.2.2)

noncomputable def firstSlot : Slot (piece ord b h f t) [] (line b h)
    ([] ++ (Rack (field b f) n ++ field b t)) :=
  let low := ((undye (line b f) ord (Adopt.same _)).split
    (Adopt.same (line b t))).thenDo (unite _ _)
  (Slot.sole (line b h)).exit low

noncomputable def lastSlot : Slot (piece ord b h f t) (field b h ++ (Rack (field b f) n ++ []))
    (line b t) [] :=
  ((Slot.sole (line b t)).enter (undye (line b f) ord (Adopt.same _))).enter
    (Adopt.same (line b h))

noncomputable def leadingAxis := wings P G B (firstSlot ord b h f t)
noncomputable def trailingAxis := wings P G B (lastSlot ord b h f t)

end InterchangeFrame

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

noncomputable def decode (o : Op) (h : Valid b n o) : Lag (Fin n) b :=
  let a : Spot (Fin n) := ((target o).1, ⟨(target o).2, h.1⟩)
  let k : Spot (Fin n) := ((source o).1, ⟨(source o).2, h.2.1⟩)
  if h0 : tag o = 0 then
    .width a (spanOf o (by rcases h.2.2 with hw | hg | hp <;> grind))
  else if h1 : tag o = 1 then
    if hz : numerator o = 0 then .gather a k none else
    .gather a k (some (spanOf o (by rcases h.2.2 with hw | hg | hp <;> grind)))
  else .pivot a.2 k.2

noncomputable def decodeWord (w : Word) (h : admissible b n w = true) : List (Lag (Fin n) b) :=
  w.attach.map fun o => decode o.1 (members w h o.1 o.2).1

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

noncomputable abbrev pivotOps {J : Type} (b : ℕ) (pairs : List (J × J)) : List (Lag J b) :=
  pairs.map fun ⟨x,y⟩ => Lag.pivot x y

theorem pivotOps_legal {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b : ℕ) (pairs : List (J × J)) :
    ∀ a ∈ pivotOps b pairs, a.legal (ranking ord) := by
  intro a ha
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp ha
  trivial

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def one (spec : (Tally × Header) × Cuts) : Header :=
  let radix := spec.1.1
  let h := spec.1.2
  let word := h.1.map (fun _ => radix)
  let c := spec.2
  (h.1, h.2.1 ++ copies (c.1,word),
    copies (c.2.1,word) ++ (h.2.2.1 ++ copies (c.2.2.1,word)),
    copies (c.2.2.2,word) ++ h.2.2.2)

theorem one_poly : Poly one := by
  let w (s : (Tally × Header) × Cuts) := s.1.2.1.map (fun _ => s.1.1)
  have word : Poly w :=
    (show Poly (fun s : (Tally × Header) × Cuts => (s.1.2.1,s.1.1)) from by fun_prop).compose
      Packed.chamber
  have cat := (Easy.append (X:=Tally)).poly
  change Poly (fun s : (Tally × Header) × Cuts =>
    (s.1.2.1,s.1.2.2.1 ++ copies (s.2.1,w s),
      copies (s.2.2.1,w s) ++ (s.1.2.2.2.1 ++ copies (s.2.2.2.1,w s)),
      copies (s.2.2.2.2,w s) ++ s.1.2.2.2.2))
  apply Poly.pair (by fun_prop)
  apply Poly.pair (((by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.1.2.2.1)).pair
      (((by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.2.1)).pair word).compose copies_poly)).compose cat)
  apply Poly.pair
  · exact ((((by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.2.2.1)).pair word).compose
      copies_poly).pair (((by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.1.2.2.2.1)).pair
      (((by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.2.2.2.1)).pair word).compose copies_poly)).compose cat)).compose cat
  · exact ((((by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.2.2.2.2)).pair word).compose copies_poly).pair
      (by fun_prop : Poly (fun s : (Tally × Header) × Cuts => s.1.2.2.2.2))).compose cat

noncomputable def plan (p : Spec × Header) : List Header :=
  p.1.2.map (fun cuts => one ((p.1.1,p.2),cuts))

theorem plan_poly : Poly plan :=
  (show Poly (fun p : Spec × Header => ((p.1.1,p.2),p.1.2)) from by fun_prop).compose
    (Poly.push default default one_poly)

theorem one_header {J : Type} {n : ℕ} (ord : J ≃ Fin n) (p g s : Tape) (b f : ℕ) (x y : J) :
    one ((tally b,header f p g s),tally (ord x).val,tally (n-(ord x).val-1),
      tally (ord y).val,tally (n-(ord y).val-1)) =
    header f (preamble ord p g (field b f) (false,x))
      (silence ord g (field b f) (false,x) (true,y)) (appendix ord g s (field b f) (true,y)) := by
  simp only [one, header, shape_field, copy_shape, preamble_false, silence_false_true, appendix_true,
    leftF, rightF, ranking]
  simp [shape]

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressCommand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def headerTime (spec : Spec) (h : Header) (K d : ℕ) : ℕ :=
  5 * size spec + K * (size (spec,h) + 1)^d + 20

/-- The fixed kernel can be chosen once, independently of every parameter
of an interchange and of the number of pivots in its program. -/
theorem exists_core :
    ∃ (core : Cmd) (R K d : ℕ),
      (∀ spec : Spec, Within R (command core spec)) ∧
      ∀ spec h (stream : Tree) env deck,
        Fits env (prepare core spec) (pile 0 (.fork (send h) stream) deck)
          (pile 0 (.fork (send (plan (spec,h))) stream) deck) (headerTime spec h K d) := by
  obtain ⟨u,⟨d,C,hbound⟩,c,D,hc⟩ := plan_poly
  obtain ⟨R,hR,hcode,hbatch⟩ : ∃ R : ℕ, 0 < R ∧ Within R c ∧ Within R (batch (.again 1)) := by
    exact ((eventually_gt_atTop (0 : ℕ)).and ((RegisterSelect.within_eventually c).and
      (RegisterSelect.within_eventually (batch (.again 1))))).exists
  refine ⟨c,R,D*(C+1),d,?_,?_⟩
  · intro spec
    have pv := (prepare_within (R:=R) (i:=0) (send spec)).mpr hR
    exact ⟨(splitRoot_within.mpr ⟨hR,trivial,trivial,⟨⟨pv,⟨hR,hcode⟩⟩,hR⟩⟩),hbatch⟩
  · intro spec h stream env deck
    let saved := pile 0 stream deck
    have push := Task.fits_prepare 0 (send spec) env (pile 0 (send h) saved)
    have packed := fits_pack (send spec) (send h) saved 0 env
    have run := hc (spec,h) env saved
    have finish := fits_pack (send (plan (spec,h))) stream deck 0 env
    have pre := fits_pair (c:=fun _ => .pass) ((push.join (packed.join run)).join finish)
    refine pre.mono ?_
    have hh := hbound (spec,h)
    have pos : 1 ≤ (size (spec,h) + 1)^d := Nat.one_le_pow _ _ (by omega)
    have bound : D * (u (spec,h) + 1) ≤ D * (C+1) * (size (spec,h) + 1)^d := by
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    unfold headerTime size at *
    omega

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMColorBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

noncomputable def maskTags (k : ℕ) (s : Tagged) :=
  s.map fun z => (decide (z.1 = k), z.2)

theorem read_mask (k : ℕ) (s : Tagged) :
    Ribbon.read true (maskTags k s) = Ribbon.read k s := by
  unfold Ribbon.read maskTags
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  by_cases h : z.1 = k <;> simp [Ribbon.keep, h]

theorem Rows.class_eq (r : Rows) (k : ℕ) :
    pass (r.values, r.masks k) = r.target.map (Ribbon.keep k) := by
  have agree := (read_mask k r.source).trans ((r.lanes k).trans (read_mask k r.target).symm)
  have e := pass_eq agree
  simp only [maskTags, List.map_map, Function.comp_def] at e
  rw [show r.values = r.source.map (fun z => z.2) from rfl, Rows.masks, taggedMask, taggedMask, e]
  apply List.map_congr_left
  intro z _
  by_cases h : z.1 = k <;> simp [Ribbon.keep, h]

noncomputable def partialRows (r : Rows) (ks : List ℕ) := r.target.map (Ribbon.collect ks)
noncomputable def carry (r : Rows) (ks : List ℕ) := (r.values, partialRows r ks)

theorem step_correct (r : Rows) (k : ℕ) (ks : List ℕ) (hk : k ∉ ks) :
    step (r.masks k, carry r ks) = carry r (k :: ks) := by
  simp only [step, carry, partialRows, r.class_eq, Ribbon.collecting _ _ _ hk]

theorem seed_correct (r : Rows) : seed r.values = carry r [] := by
  unfold seed carry
  apply congrArg (Prod.mk r.values)
  change (r.source.map Prod.snd).map (fun _ => ([] : List Tree)) = r.target.map (Ribbon.collect [])
  have e : Ribbon.collect (B := Tree) ([] : List ℕ) = fun _ => [] := by funext z; simp [Ribbon.collect]
  rw [e, List.map_const', List.map_const', List.length_map, r.lengths]

theorem mask_size (s : Tagged) (k : ℕ) : size (taggedMask k s) = 2 * s.length + 1 := by
  induction s with
  | nil => rfl
  | cons z s ih => simp [taggedMask] at ih ⊢; omega

theorem len_values (s : Tagged) : s.length ≤ size (s.map Prod.snd) := by
  induction s with
  | nil => simp
  | cons z s ih => simp; omega

theorem partial_size (ks : List ℕ) (s : Tagged) :
    size (s.map (Ribbon.collect ks)) ≤ 3 * size (s.map Prod.snd) := by
  induction s with
  | nil => simp
  | cons z s ih =>
    by_cases h : z.1 ∈ ks <;> simp [Ribbon.collect, h] at ih ⊢ <;> omega

theorem step_size (r : Rows) (k : ℕ) (ks : List ℕ) :
    size (r.masks k, carry r ks) ≤ 10 * r.volume := by
  simp only [Rows.masks, carry, partialRows, size_prod, mask_size, Rows.volume, Rows.values, Rows.answer]
  have hs := len_values r.source
  have hd := len_values r.target
  have hp := partial_size ks r.target
  omega

noncomputable abbrev StepCase := {v : ℕ × List ℕ × Rows // (v.1 :: v.2.1).Nodup}

theorem fold_program :
    Task (fun j : {v : List ℕ × Rows // v.1.Nodup} =>
      j.val.2.volume + Task.foldCost (fun k _ => 10*j.val.2.volume + (send (j.val.2.masks k)).count) j.val.1)
      (fun j => .fork (Task.forest (send ∘ j.val.2.masks) j.val.1) (send j.val.2.values))
      (fun j => send (carry j.val.2 j.val.1)) := by
  apply Task.foldRight (b := Rows.volume) (f := fun ks r => send (carry r ks))
    (seed := fun r => send r.values) (D := fun ks (_ : Rows) => ks.Nodup)
    (p := fun r k => send (r.masks k)) (a := fun _ _ r => 10 * r.volume)
    (fun _ _ _ h => h.of_cons)
  · have z : Easy seed := by unfold seed; fun_prop
    have e := z.on (fun j : {r : Rows // ([] : List ℕ).Nodup} => j.val.values)
    apply ((e.conform (fun _ => rfl) (fun _ => rfl) (fun j => congrArg send (seed_correct j.val)))).mono
    intro j
    unfold Rows.volume
    omega
  · have e := easy_step.on (fun j : StepCase => (j.val.2.2.masks j.val.1, carry j.val.2.2 j.val.2.1))
    apply ((e.conform (fun _ => rfl) (fun _ => rfl) (fun j =>
      congrArg send (step_correct _ _ _ (List.nodup_cons.mp j.property).1)))).mono
    intro j
    exact step_size ..

theorem mask_count (r : Rows) (k : ℕ) : (send (r.masks k)).count + 1 ≤ 10 * r.volume := by
  have hs := len_values r.source
  have hd := len_values r.target
  change size (r.masks k) + 1 ≤ _
  simp only [Rows.masks, size_prod, mask_size, Rows.volume, Rows.values, Rows.answer]
  omega

theorem fold_work (r : Rows) (ks : List ℕ) :
    Task.foldCost (fun k _ => 10 * r.volume + (send (r.masks k)).count) ks ≤
      20 * (ks.length * r.volume) + 1 := by
  induction ks with
  | nil => simp [Task.foldCost]
  | cons k ks ih =>
    have h := mask_count r k
    simp only [Task.foldCost, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

theorem flat_result (x : Batch) : (partialRows x.toRows x.colors).flatten = x.answer := by
  have eq : partialRows x.toRows x.colors = x.target.map (fun z => [z.2]) := by
    apply List.map_congr_left
    exact fun z hz => by simp [Ribbon.collect, x.covers z hz]
  rw [eq]
  change _ = x.target.map Prod.snd
  generalize x.target = l
  induction l with
  | nil => rfl
  | cons z l ih => simp [ih]

/-- A single machine reads the runtime mask bank, matches each class in order,
and flattens the completed destination. Its constant is independent of the
class catalog, radix, input length, address functions, and record contents. -/
theorem batch_task : Task Batch.work Batch.query (fun x => send x.answer) := by
  have fold := fold_program.on (fun x : Batch => ⟨(x.colors,x.toRows),x.distinct⟩)
  have finish : Easy (fun i : List Tree × List (List Tree) => i.2.flatten) := by fun_prop
  have done := finish.on (fun x : Batch => carry x.toRows x.colors)
  have run := fold.compose done
  refine (run.conform (fun _ => rfl) (fun x => ?_) (fun x => congrArg send (flat_result x))).bound 30 ?_
  · change Tree.fork _ (send x.values) = Tree.fork _ (send x.values)
    congr 1
    exact (Task.forest_map send x.masks x.colors).symm.trans (Task.forest_send _)
  · intro x
    have hw := fold_work x.toRows x.colors
    have hp := partial_size x.colors x.target
    dsimp only [carry, partialRows, size_prod, Batch.work]
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [Rows.volume, Rows.values, Rows.answer] at *
    omega

end InterchangeROMColors

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling source and destination mask banks

The same descriptor processor runs on every pair of projections in a
runtime-length catalog. The data stream stays parked during this whole loop.
After the masks have been produced, one fixed stable routing program consumes
the mask bank and the stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMColors Space

variable {D : Type} (desc mask : D → Tree) (cost : D → ℕ)

noncomputable def pairPrice (p : D × D) := (desc p.1).count + cost p.2 + cost p.1

noncomputable def bankPrice (xs : List (D × D)) :=
  costSum (pairPrice desc cost) xs + (Task.forest (pairDesc desc) xs).count

theorem bank_task (each : Task cost desc mask) :
    Task (bankPrice desc cost) (Task.forest (pairDesc desc)) (Task.forest (pairMasks mask)) := by
  have pairRun : Task (pairPrice desc cost) (pairDesc desc) (pairMasks mask) :=
    (((each.on (Prod.snd : D × D → D)).right (desc ∘ Prod.fst)).compose
      ((each.on (Prod.fst : D × D → D)).left (mask ∘ Prod.snd)))
  let valid (_ : Unit) (_ : D × D) := True
  have run := Task.mapTask Unit (fun _ => pairDesc desc) (fun _ => pairMasks mask)
    (a:=fun _ => pairPrice desc cost) (B:=valid)
    (pairRun.on (fun s : {s : Unit × (D × D) // valid s.1 s.2} => s.val.2))
  exact run.on fun xs : List (D × D) => ⟨((),xs), by simp [valid]⟩

namespace BankInput

variable {mask}

noncomputable def before (x : BankInput D mask) : Tree := .fork (Task.forest (pairDesc desc) x.configs)
  (send (x.rows.source.map Prod.snd))

theorem ready (x : BankInput D mask) :
    Task.forest (pairMasks mask) x.configs = send (x.rows.colors.map x.rows.masks) := by
  let cols := x.rows.colors
  change Task.forest _ (cols.map x.faces) = send (cols.map x.rows.masks)
  have ok := x.correct
  change ∀ k ∈ cols, _ at ok
  revert ok
  generalize cols = ls
  intro ok
  induction ls with
  | nil => rfl
  | cons c cols ih =>
    simp only [List.map_cons,Task.forest_cons,send_cons, ok c List.mem_cons_self,
      ih (fun k hk => ok k (List.mem_cons_of_mem _ hk))]

noncomputable def total (x : BankInput D mask) := bankPrice desc cost x.configs + x.rows.work

theorem program (each : Task cost desc mask) :
    Task (total desc cost) (before desc) (fun x : BankInput D mask => x.rows.answer) := by
  have generate := ((bank_task desc mask cost each).on (@configs D mask)).left
    (fun x : BankInput D mask => send (x.rows.source.map Prod.snd))
  let e : (ℕ × ℕ) ↪ ℕ := ⟨fun p => Nat.pair p.1 p.2,fun x y h => by
    simpa only [Nat.unpair_pair] using congrArg Nat.unpair h⟩
  have route := InterchangeROMColors.batch_task.on (fun x : BankInput D mask => x.rows.encode e)
  have physical : Task (fun x : BankInput D mask => x.rows.work) (fun x => x.rows.query)
      (fun x => x.rows.answer) := by
    simpa only [Labeled.encode_work,Labeled.encode_query,Labeled.encode_answer] using route
  apply (generate.conform (fun _ => rfl) (fun _ => rfl)
    (fun x => congrArg (fun h => Tree.fork h (send (x.rows.source.map Prod.snd))) x.ready)).compose physical

end BankInput
end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralHeaders
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Construct all the early-field fibres, in order, from only the physical
field and suffix rulers. -/
theorem nestedMasks (h : (i : I) → Series (H i)) (t : (i : I) → Series (T i))
    (hh : ∀ i, 0 < (h i).count) (ht : ∀ i, 0 < (t i).count)
    (before equal after : A) {w : I → ℝ} {src : I → Tree}
    (hm : ∀ i, (((h i).count * ((h i).count * (t i).count) : ℕ) : ℝ) ≤ w i)
    (hd : Carries w src (fun i => send (tally (h i).count)))
    (hs : Carries w src (fun i => send (tally (t i).count))) :
    Carries w src (fun i => stripe (h i) fun x => stripe ((h i).cart (t i)) fun y =>
      send (mask (h i) ((h i).index x) before equal after y.1)) := by
  apply rows_of_ranks h t hh ht before equal after hm hd hs
  simp_rw [rank_stripe]
  apply hd.sequence
  refine ⟨hd.budget, _, enumerate_ranks.on (fun i => tally (h i).count), 5, fun i => ?_⟩
  have small : ((h i).count + 1)^2 ≤ 4 * ((h i).count * ((h i).count * (t i).count)) := by
    calc
      _ ≤ (2 * (h i).count)^2 := Nat.pow_le_pow_left (by have := hh i; omega) 2
      _ = 4 * ((h i).count * (h i).count) := by ring
      _ ≤ _ := by
        gcongr
        exact Nat.le_mul_of_pos_right _ (ht i)
  have b : ((((h i).count + 1)^2 : ℕ) : ℝ) ≤ 4 * w i := by
    calc
      _ ≤ 4 * (((h i).count * ((h i).count * (t i).count) : ℕ) : ℝ) := by exact_mod_cast small
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (by norm_num)
  have := hd.budget i
  simp only [tally_length, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at *
  linarith

end SpectralHeaders

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

theorem rankTag_number {b f : ℕ} [NeZero b] (a c : Block b f) :
    rankTag (line b f) a c = InterchangeSpectralStep.direction (number a) (number c) := by
  unfold rankTag InterchangeSpectralStep.direction
  simp only [rank_lt, Equiv.apply_eq_iff_eq]
  rcases lt_trichotomy (number a) (number c) with lt | eq | gt
  · simp [lt, ne_of_lt lt, not_lt_of_gt lt, show c ≠ a by rintro rfl; omega]
  · have e := number_inj b f eq
    simp [e]
  · simp [gt, ne_of_gt gt, not_lt_of_gt gt]

end SpectralMask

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

noncomputable abbrev Rows := InterchangeAffineMask.Row Word × InterchangeAffineMask.Row Word
noncomputable abbrev Class := InterchangeAffineMask.Class Word
noncomputable abbrev Static := Rows × List Class
noncomputable abbrev Template := (Location × Location) × Static
noncomputable abbrev Face := InterchangeAffineMask.Header Word × Shape3 × Shape3
noncomputable abbrev Stem := (Word × Rows) × Shape3 × Shape3

noncomputable def comparisons (p : Stem × Class) : Face × Face :=
  let split := p.1.1
  (((split,p.2),p.1.2),(((split.1,split.2.2,split.2.1),p.2.2,p.2.1),p.1.2))

theorem comparisons_poly : Poly comparisons := by
  unfold comparisons
  fun_prop

noncomputable def build (power : Tally × Tally → Word) (p : Template × Header) : List (Face × Face) :=
  let static := p.1.2
  let z := power (p.1.1.1.2.1,p.2.1)
  let left := projection (p.1.1.1,p.2)
  let right := projection (p.1.1.2,p.2)
  static.2.map fun key => comparisons (((z,static.1),left,right),key)

theorem build_poly {power : Tally × Tally → Word} (hp : Poly power) : Poly (build power) := by
  let pre (p : Template × Header) : Stem × List Class :=
    (((power (p.1.1.1.2.1,p.2.1),p.1.2.1),projection (p.1.1.1,p.2),projection (p.1.1.2,p.2)),p.1.2.2)
  have h : Poly pre := by
    unfold pre
    apply Poly.pair _ (by fun_prop)
    apply Poly.pair
    · apply Poly.pair _ (by fun_prop)
      exact (show Poly (fun p : Template × Header => (p.1.1.1.2.1,p.2.1)) from by fun_prop).compose hp
    · apply Poly.pair
      · exact (show Poly (fun p : Template × Header => (p.1.1.1,p.2)) from by fun_prop).compose projection_poly
      · exact (show Poly (fun p : Template × Header => (p.1.1.2,p.2)) from by fun_prop).compose projection_poly
  exact h.compose (Poly.push default default comparisons_poly)

noncomputable abbrev tag (z : Comparison) := send z.desc

/-- The logical comparisons identify the physical layout and carry masks.
The serialized configuration passed to the command is defined by 'build'
using only the literal and the live header. -/
structure Input (power : Tally × Tally → Word) extends BankInput Comparison Comparison.result where
  static : Template
  layout : Header
  describes : send (build power (static,layout)) = Task.forest (pairDesc tag) toBankInput.configs

noncomputable def input {power} (x : Input power) : Tree :=
  .fork (send x.layout) (send (x.rows.source.map Prod.snd))

/-- Only the single template tree is installed by generated code. -/
noncomputable def compile (core : Cmd) (static : Template) : Cmd :=
  (Task.prepare 0 (send static)).join ((pack 0).join core)

theorem shuffle :
    Easy (fun p : Template × (Header × List Tree) => ((p.1,p.2.1),p.2.2)) := by fun_prop

end Affine
end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirror
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem scaffold :
    Task (fun x : Instance => size x.dims + x.cells)
      (fun x => send x.dims) (fun x => send (allCuts x)) := by
  let set (x : Dims3) := ((x.1 ++ x.2.1,x.2.2),(x.1,x.2.1))
  have rearrange : Easy set := by unfold set; fun_prop
  let t (x : Instance) : SolidPair := (⟨x.before ++ x.axis, (solid_cat ..).mpr ⟨x.hbefore,x.haxis⟩⟩,
    ⟨x.after_,x.hafter⟩)
  let u (x : Instance) : SolidPair := (⟨x.before,x.hbefore⟩,⟨x.axis,x.haxis⟩)
  have fst := (cut_program.on t).left (fun x => send (shape x.before,shape x.axis))
  have snd := (cut_program.on u).right (fun x => send (cuts (room (x.before ++ x.axis)) (room x.after_)))
  have pre := rearrange.on Instance.dims
  have prep := pre.conform (fun _ => rfl) (fun _ => rfl) (fun x => show send (set x.dims) =
      Tree.fork (send (shape (t x).1.val,shape (t x).2.val)) (send (shape (u x).1.val,shape (u x).2.val))
    by simp [set,Instance.dims,t,u,shape])
  have task := (prep.compose fst).compose snd
  refine (task.conform (fun _ => rfl) (fun _ => rfl) (fun x => by simp [u,allCuts,room_cat])).bound 13 ?_
  intro x
  have hp := wide _ x.hbefore
  have hf := wide _ x.haxis
  have hs := wide _ x.hafter
  have ab := Nat.le_mul_of_pos_right (room x.before * room x.axis) hs
  change size x.dims + room (x.before ++ x.axis)*room x.after_ +
    ((send (cuts (room (x.before ++ x.axis)) (room x.after_))).count + room x.before*room x.axis) + 1 ≤ _
  simp only [room_cat,send_count,cuts_size,Instance.cells,Nat.mul_add]
  rw [Nat.mul_left_comm (room x.before * room x.axis) 2, Nat.mul_comm (room x.before * room x.axis) 2]
  omega

theorem mirror_task : Task Instance.work Instance.query Instance.answer := by
  have sc := scaffold.left (fun x => send x.flat)
  have mv := route_easy.on (fun x => (allCuts x,x.flat))
  have run := sc.compose mv
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun x => congrArg send (route_eq x))).bound 30 ?_
  intro x
  have ab := Nat.le_mul_of_pos_right (room x.before * room x.axis) (wide _ x.hafter)
  have a := Nat.le_mul_of_pos_right (room x.before) (wide _ x.haxis)
  simp only [Instance.work,Instance.query,Tree.count,send_count,Instance.cells,allCuts,
    size_prod,cuts_size,Nat.mul_add]
  rw [Nat.mul_left_comm (room x.before * room x.axis) 2, Nat.mul_comm (room x.before * room x.axis) 2,
    Nat.mul_left_comm (room x.before) 2, Nat.mul_comm (room x.before) 2]
  omega

/-- One bounded physical program for every shape and every record stream. -/
theorem mirror_bounded : BoundedTask Instance.work Instance.work Instance.query Instance.answer := by
  apply (BoundedTask.of_time mirror_task).bound 1 2
  · simp
  · intro x
    change x.query.count + (x.query.count + x.cells) + 1 ≤ _
    dsimp [Instance.work]
    omega

noncomputable def command : Cmd := mirror_bounded.choose

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirrorCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective specialization of a physical native field reversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.Space
  NearSquareRoot.InterchangeROMAddress CommonRegisters RegisterWitness GeneratorSyntax

/-- Install a unary location literal beside the parent header, project it to
three physical shapes, and pass the outstanding stream through untouched. -/
noncomputable def selectHeader (core : Cmd) (place : Location) : Cmd :=
  splitRoot 0 (fun _ => .pass)
    (((Task.prepare 0 (send place)).join ((pack 0).join core)).join (pack 0))

noncomputable def projectTime (K d : ℕ) (place : Location) (h : Header) :=
  5*size place + K*(size (place,h)+1)^d + 20

theorem exists_projector :
    ∃ core : Cmd, ∃ K d : ℕ, ∀ (place : Location) (h : Header) stream env deck,
      Fits env (selectHeader core place) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (projection (place,h))) stream) deck) (projectTime K d place h) := by
  obtain ⟨u,⟨d,C,hbound⟩,c,D,hc⟩ := projection_poly
  refine ⟨c,D*(C+1),d,?_⟩
  intro place h stream env deck
  let saved := pile 0 stream deck
  have push := Task.fits_prepare 0 (send place) env (pile 0 (send h) saved)
  have packed := fits_pack (send place) (send h) saved 0 env
  have run := hc (place,h) env saved
  have finish := fits_pack (send (projection (place,h))) stream deck 0 env
  have pre := fits_pair (c:=fun _ => .pass) ((push.join (packed.join run)).join finish)
  refine pre.mono ?_
  have hh := hbound (place,h)
  have pos : 1 ≤ (size (place,h)+1)^d := Nat.one_le_pow _ _ (by omega)
  have upper : D*(u (place,h)+1) ≤ D*(C+1)*(size (place,h)+1)^d := by
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold projectTime size at *
  omega

/-- A constant across all radices, extents, slots and templates. -/
noncomputable def projector : Cmd := exists_projector.choose

noncomputable def selectAndRun (core kernel : Cmd) (place : Location) : Cmd :=
  (selectHeader core place).join kernel

/-- Each parameter-dependent instruction consists of a literal installation
and two fixed native routines. -/
noncomputable def compiled (place : Location) : Cmd := selectAndRun projector command place

/-- A location descriptor for the P192 compiler may be supplied completely
numerically, before the input width or any spectator shape is known. -/
noncomputable def numericLocation (p n : ℕ) (slot : Bool × ℕ) : Location :=
  (slot.1,tally p,tally n,tally slot.2,tally (n-slot.2-1))

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCarve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem carve_task : BoundedTask (fun x : Grid => x.query.count+1) (fun x => x.query.count+1)
    Grid.query Grid.nested := by
  let w (x : Grid) : ℝ := ((x.query.count+1 : ℕ) : ℝ)
  have pos : ∀ i, 1 ≤ w i := by intro i; dsimp only [w]; exact_mod_cast Nat.le_add_left 1 _
  have vol : Volume w Grid.query := ⟨1,fun i => by simp [w]⟩
  have head := Carries.dropRight (p:=fun i : Grid => send i.header) (r:=Grid.flat) pos
    (Volume.left vol) (Volume.right vol)
  have raw := Carries.dropLeft (p:=fun i : Grid => send i.header) (r:=Grid.flat) pos
    (Volume.left vol) (Volume.right vol)
  have fst := head.chain (Carries.func pos head.out (Prod.fst : Tally × Tally × Tally → _) Easy.fst)
  have sec := head.chain (Carries.func pos head.out (fun z : Tally × Tally × Tally => z.2.1) (by fun_prop))
  have third := head.chain (Carries.func pos head.out (fun z : Tally × Tally × Tally => z.2.2) (by fun_prop))
  have query : (fun x : Grid => (send x.header).fork x.flat) = Grid.query := rfl
  rw [query] at fst sec third
  have rims : Rim w Grid.query Grid.pre := ⟨by simpa only [Roll,Grid.pre,Series.count_natural,Grid.header] using fst, by
    intro i; simpa only [Grid.pre,Series.count_natural] using i.hp⟩
  have rimd : Rim w Grid.query Grid.mid := ⟨by simpa only [Roll,Grid.mid,Series.count_natural,Grid.header] using sec, by
    intro i; simpa only [Grid.mid,Series.count_natural] using i.hd⟩
  have rimt : Roll w Grid.query Grid.tail_ := by simpa only [Roll,Grid.tail_,Series.count_natural,Grid.header] using third
  have pd (x : Grid) : x.p*x.d ≤ x.query.count+1 := by
    have num := Nat.le_mul_of_pos_right (x.p*x.d) x.ht
    have all := x.cells
    dsimp only [Grid.query,Tree.count]
    omega
  have area (x : Grid) : x.p*x.d*x.t ≤ x.query.count+1 := by
    have all := x.cells
    dsimp only [Grid.query,Tree.count]
    omega
  have wide := Rim.mulR Grid.pre Grid.mid rims rimd ⟨1,fun x => by
    rw [Grid.pre,Grid.mid,Series.count_natural,Series.count_natural]
    simp only [Nat.cast_one,one_mul,w]
    exact_mod_cast pd x⟩
  let inner (x : Grid) (z : Fin x.p × Fin x.d) := stripe x.tail_ fun k => x.v (z,k)
  have outer := Strip.carve Grid.wide_ Grid.tail_ Grid.v raw (wide.pay.twice rimt) ⟨4,fun x => by
    simp only [Grid.wide_,Series.count_cart,Grid.pre,Grid.mid,Grid.tail_,Series.count_natural,Nat.cast_mul]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,w] using rectangle (x.p*x.d) x.t (x.query.count+1)
      (Nat.mul_pos x.hp x.hd) x.ht (area x)⟩
  have last := Strip.carve Grid.pre Grid.mid inner outer (rims.pay.twice rimd.pay) ⟨4,fun x => by
    simp only [Grid.pre,Grid.mid,Series.count_natural]
    exact rectangle x.p x.d (x.query.count+1) x.hp x.hd (pd x)⟩
  exact (carries_bounded last).conform (fun x => Nat.ceil_natCast _) (fun x => Nat.ceil_natCast _)
    (fun _ => rfl) (fun _ => rfl)

theorem flatten_task : BoundedTask (fun x : Grid => x.nested.count+1) (fun x => x.nested.count+1)
    Grid.nested Grid.flat := by
  let w (x : Grid) : ℝ := ((x.nested.count+1 : ℕ) : ℝ)
  have pos : ∀ i, 1 ≤ w i := by intro i; dsimp only [w]; exact_mod_cast Nat.le_add_left 1 _
  have vol : Volume w Grid.nested := ⟨1,fun i => by simp [w]⟩
  have inner := Strip.flatten Grid.pre Grid.mid
    (fun x z => stripe x.tail_ fun k => x.v (z,k)) (Carries.idles pos vol)
  have flat := Strip.flatten Grid.wide_ Grid.tail_ Grid.v inner
  exact (carries_bounded flat).conform (fun x => Nat.ceil_natCast _) (fun x => Nat.ceil_natCast _)
    (fun _ => rfl) (fun _ => rfl)

noncomputable def carveCommand : Cmd := carve_task.choose
noncomputable def flattenCommand : Cmd := flatten_task.choose

theorem model_flat {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hp hd ht) (v : (A × D) × T → Tree) :
    (model p d t hp hd ht v).flat = stripe ((p.cart d).cart t) v :=
  (((rank p).split (rank d)).split (rank t)).packet v |>.symm

theorem model_nested {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hp hd ht) (v : (A × D) × T → Tree) :
    (model p d t hp hd ht v).nested = stripe p (fun i => stripe d fun j => stripe t fun k => v ((i,j),k)) := by
  simp only [Grid.nested,Grid.pre,Grid.mid,Grid.tail_,model]
  rw [(rank p).packet]
  apply congrArg (stripe (Series.natural p.count))
  funext i
  dsimp only [Function.comp_apply]
  rw [(rank d).packet]
  apply congrArg (stripe (Series.natural d.count))
  funext j
  dsimp only [Function.comp_apply]
  exact ((rank t).packet (fun k => v ((p.follow i,d.follow j),k))).symm

/-- Uniform physical carve with arbitrary native series and arbitrary trees. -/
theorem carve_bounded : ∃ C : ℕ, ∀ {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (_ : 0 < p.count) (_ : 0 < d.count) (_ : 0 < t.count) (v : (A × D) × T → Tree) env deck base,
    DeckCap base deck →
    let input := Tree.fork (send (tally p.count,tally d.count,tally t.count)) (stripe ((p.cart d).cart t) v)
    let w := C*(input.count+2)
    BoundedFits env carveCommand (pile 0 input deck)
      (pile 0 (stripe p fun i => stripe d fun j => stripe t fun k => v ((i,j),k)) deck) w (base+w) w := by
  obtain ⟨C,run⟩ := carve_task.choose_spec
  refine ⟨C,?_⟩
  intro A D T p d t hp hd ht v env deck base htape
  have h := run (model p d t hp hd ht v) env deck base htape
  simp only [Grid.query,model_flat,model_nested] at h
  change BoundedFits env carveCommand _ _ _ _ _
  exact h

theorem flatten_bounded : ∃ C : ℕ, ∀ {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (_ : 0 < p.count) (_ : 0 < d.count) (_ : 0 < t.count) (v : (A × D) × T → Tree) env deck base,
    DeckCap base deck →
    let input := stripe p fun i => stripe d fun j => stripe t fun k => v ((i,j),k)
    let w := C*(input.count+2)
    BoundedFits env flattenCommand (pile 0 input deck) (pile 0 (stripe ((p.cart d).cart t) v) deck)
      w (base+w) w := by
  obtain ⟨C,run⟩ := flatten_task.choose_spec
  refine ⟨C,?_⟩
  intro A D T p d t hp hd ht v env deck base htape
  have h := run (model p d t hp hd ht v) env deck base htape
  simpa only [model_flat,model_nested,flattenCommand,Nat.add_assoc] using h

end InterchangeROMBankCarve

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled table calls on aligned column banks

A scaffold provides one empty leaf for each record. A nonempty input bank
supplies the same scaffold by erasing one of its columns. A record operation
then acts on the ordered tuple of input fields and produces its output tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

noncomputable def eraseCell : Cmd := (discard 0).join (give 0 false)

noncomputable def scaffold (rank : ℕ) : Cmd :=
  (clone 0 1 2).join ((cellCommand rank).join ((mapCommand eraseCell).join ((move 1 0 2).join (pack 0))))

/-- A compiled conjugation on a bank supplied together with its empty-row scaffold. -/
noncomputable def alignedCore {L : Type} [DecidableEq L] (dst : Series L) (op : Cmd) : Cmd :=
  blendCommand.join ((mapCommand op).join (transposeCommand dst))

/-- A nonempty bank obtains its row count and scaffold by one physical column read. -/
noncomputable def alignedCommand {L : Type} [DecidableEq L] (rank : ℕ) (dst : Series L) (op : Cmd) : Cmd :=
  (scaffold rank).join (alignedCore dst op)

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (blendInput)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (colForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (emptyRows)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- A command on one pair of actual tree buffers, with separate clock and
space coefficients. Neither coefficient depends on any buffer length. -/
noncomputable def Run (c : Cmd) (time space : ℕ) (x y : Tree) : Prop :=
  ∀ env r base, DeckCap base r → BoundedFits env c (pile 0 x r) (pile 0 y r)
    (time * amount x y) (base + space * amount x y) (space * amount x y)

noncomputable def padOne (b W u : ℕ) : Cmd :=
  seriesCommand (fun j => cellCommand ((j*W+u)%b)) (List.range (BatchRows.groups b W))

noncomputable def pad (b W : ℕ) : Cmd := seriesCommand (fun u => mapCommand (padOne b W u)) (List.range W)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def carveCoeff : ℕ := carve_bounded.choose
noncomputable def flattenCoeff : ℕ := flatten_bounded.choose

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Opening a bank of flat center rows

Each numeric selector preserves the three shared rulers during its scan, then
carves the selected row. The first carved row supplies the prefix scaffold used
to discard padding during the inverse bank permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication Code Strip
open CommonRegisters GeneratorSyntax LoomRegisters Space InterchangeROMBankCarve

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)

noncomputable def openCell (i : ℕ) : Cmd :=
  (InterchangeROM.underHeader (cellCommand i)).join carveCommand

/-- One compiled bank opening, with the bank width in the file and all three
row dimensions supplied on the physical input tape. -/
noncomputable def openBank (W : ℕ) : Cmd :=
  (seriesCommand openCell (List.range W)).join (scaffold 0)

noncomputable def openTime (W : ℕ) := chainCoeff ((W+1)*(chainCoeff 105 carveCoeff 1+100)) 441 1
noncomputable def openSpace := chainCoeff (chainCoeff 106 carveCoeff 1+70) 442 1

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankPack
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Banking the raw center stream in physical register order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  GeneratorSyntax CommonRegisters LoomRegisters InterchangeROMBankCarve

noncomputable def bank (b W : ℕ) : Cmd :=
  (carveCommand.join (pad b W)).join (mapCommand flattenCommand)

noncomputable def bankTime (b W : ℕ) : ℕ :=
  chainCoeff (chainCoeff carveCoeff ((W+1)*((BatchRows.groups b W+1)*190+210)) 5)
    (flattenCoeff+110) 5

noncomputable def bankSpace : ℕ :=
  chainCoeff (chainCoeff carveCoeff 281 5) (flattenCoeff+50) 5

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankUnpad
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the genuine digits from a padded bank

The supplied blank row scaffold transposes the bank to prefix-major order.
At each prefix the quotient and remainder select one cell for each genuine
digit, omitting all padding in the final group. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.LoomRegisters NearSquareRoot.CommonRegisters NearSquareRoot.Space NearSquareRoot.GeneratorSyntax

/-- Both selections address literal natural-order stripes. -/
noncomputable def unpadCell (W d : ℕ) : Cmd :=
  (cellCommand (d % W)).join (cellCommand (d / W))

noncomputable def unpadRow (b W : ℕ) : Cmd := seriesCommand (unpadCell W) (List.range b)

noncomputable def unpad (b W : ℕ) : Cmd := blendCommand.join (mapCommand (unpadRow b W))

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankWires
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The inverse bank and the effective time coefficients for both adapters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  GeneratorSyntax CommonRegisters LoomRegisters InterchangeROMBankCarve

noncomputable def unbank (b W : ℕ) : Cmd :=
  ((openBank W).join (unpad b W)).join flattenCommand

noncomputable def unbankTime (b W : ℕ) : ℕ :=
  chainCoeff (chainCoeff (openTime W) (2*(401*(W+1))+((b+1)*372+110)+2) 11) flattenCoeff 5

noncomputable def unbankSpace : ℕ :=
  chainCoeff (chainCoeff openSpace 995 11) flattenCoeff 5

end InterchangeROMBank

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

/-- Source and destination comparison queries for every ordered pair of ranks. -/
noncomputable def queries (h : Header) : List (MaskQuery × MaskQuery) :=
  (ranks h.2.1.length).tab fun z =>
    ((h,tally z.1.val,tally z.2.val),(h,tally z.2.val,tally z.1.val))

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

theorem sized {I : Type} {cost t : I → ℕ} {p q : I → Tree}
    (h : Task t p q) (ht : ∀ i, t i ≤ cost i) : Sized (fun i => (cost i : ℝ)+1) p q :=
  (Sized.natural h).mono (fun i => by exact_mod_cast Nat.add_le_add_right (ht i) 1)

end InterchangeROMLeafMasksShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMWordLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive call accounting inside the generated address word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeBatch NearSquareRoot.InterchangeSpace

/-- A concrete opcode consumes the common header and a row. Local cost is
added to the elementwise sum (time) and maxima (space) of its actual children. -/
noncomputable def Step {Q : Type} (job : Job Q) (cmd : Cmd) (header input output : Tree) (children : List Q)
    (t s d : ℕ) : Prop :=
  ∀ parent env (price data depth : Q → ℕ),
    (∀ y∈children, ∀ deck base, DeckCap base deck →
      BoundedFits (parent::env) parent (pile 0 (job.issue y) deck) (pile 0 (job.reply y) deck)
        (price y) (base+data y) (depth y)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent::env) cmd (pile 0 (.fork header input) deck) (pile 0 output deck)
        (t+(children.map price).sum) (base+s+childPeak data children) (d+childPeak depth children)

end InterchangeROMSequence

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

noncomputable abbrev Legal := {m : Lag (Fin n) b // m.legal (ranking ord)}
noncomputable abbrev Key := Keys P G B (Fin n) (Block b f)

end InterchangeROMSequence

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

variable {R : Type} [CommRing R]

/-- Reconstruct the physical address at a fixed triplet of spectators. -/
noncomputable def key {b f : ℕ} [NeZero b] {P G B : Dims.Tape} (p : Pin P) (g : Pin G) (s : Pin B)
    (a : SwapSpectrum.Address J (Fin (b^f))) : Keys P G B J (Block b f) :=
  (p, fun j => (fieldRank b f).symm (a j).1, g, fun j => (fieldRank b f).symm (a j).2, s)

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralFibre
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instDecidablePredCoefficientsGood _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {J C R : Type} {m : ℕ} (slot : Fin m ↪ J)

variable [DecidableEq J]

variable [CommRing R]

variable {b f : ℕ} [NeZero b] {P G B : Dims.Tape}
    (outside : Address J (Fin (b^f))) (p : Pin P) (g : Pin G) (s : Pin B)

/-- The physical key of a main-field address at fixed spectator values. -/
noncomputable def key : Address (Fin m) (Fin (b^f)) → Keys P G B J (Block b f) :=
  InterchangeSpectralRequest.key p g s ∘ fill slot outside

/-- The numerical values of both occupied fields at each physical slot. -/
noncomputable def numerical (k : Keys P G B J (Block b f)) : Address J (Fin (b^f)) := fun j =>
  (InterchangeSpectralRequest.fieldRank b f (k.2.1 j),
   InterchangeSpectralRequest.fieldRank b f (k.2.2.2.1 j))

/-- Simultaneously exchange the two occupied fields at precisely the selected slots. -/
noncomputable def swapMain (k : Keys P G B J (Block b f)) : Keys P G B J (Block b f) := by
  classical
  exact (k.1, fun j => if j ∈ Set.range slot then k.2.2.2.1 j else k.2.1 j, k.2.2.1,
    fun j => if j ∈ Set.range slot then k.2.1 j else k.2.2.2.1 j, k.2.2.2.2)

end InterchangeSpectralFibre

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestBody
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A recursion step on the literal interchange request -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeFrame

variable {I X J : Type} {b n : ℕ} [NeZero b]

noncomputable def widthView (P G B : Dims.Tape) {u v : ℕ} (eq : u = v) :
    Adopt (stock b P G B u) (stock b P G B v) := by
  subst v
  exact Adopt.same _

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouped rectangle routing for a serialized repair table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair

open Interchange Matrix StageScript SwapSpectrum

variable {R V U L B H Addr C : Type} [Field R] [Fintype V]
  [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] {m : ℕ}
variable (r : B → Rectangle L) (I J : H → L)

/-- The rectangle bank uses exactly one shared row operator for each pencil term. -/
noncomputable def stageBank (t : Spec R V U m) (M : Matrix H H R) :
    Program (StageRoute.Move r (Fin m) I J) (V → R) L L :=
  StageRoute.stage r I J M (mixerMap t.base) (fun j => mixerMap (t.term j))

end InterchangeROMRepair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def numeralWord := Task.forest numeral

noncomputable def matrixTable (p n : ℕ) (matrix : List (List ℕ)) : List (Tree × Tree) :=
  (matrixRows p n matrix).map fun uv => (numeralWord uv.1, numeralWord uv.2)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSpelling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective spellings of literal bank tables

Control generation uses the P192 four-letter alphabet. These formulas give the
actual spelling of each generated tree, including the terminator of every nested
forest. The emitted ROM can therefore consume numerical lists directly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

noncomputable def spelledTable (t : List (Tree × Tree)) : SpellingTable :=
  t.map fun uv => (spelling uv.1,spelling uv.2)

end InterchangeROMTable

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

noncomputable def encode (t : List (Tree × Tree)) : Table :=
  t.map fun uv => (uv.1.spell.map ltr,uv.2.spell.map ltr)

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query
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

noncomputable def bytes (p r c : ℕ) (f : Raw.Mat) : SpellingTable :=
  spelledTable (matrixTable (p+1) c (coefficients p r c f))

noncomputable def render {A : Type} {P : A → Type} {p n : ℕ} (rows : Series A) (pay : (a : A) → Series (P a))
    (x : Vector P p n) : List Tree :=
  List.ofFn fun i => stripe rows fun a => stripe (pay a) fun j => numeral (x a j i).val

noncomputable def charge (p r c : ℕ) (f : Raw.Mat) (H : Tree) (addresses width : ℕ) (bank : List Tree) : Allowance :=
  let D := romPayloadFactor c r (bytes p r c f) * (addresses*(width+1)+1)
  let time := 84*H.count + D + 11
  ⟨time, (packet H bank).count+time, time⟩

/-- The coefficient of the local linear scan is part of the arithmetic ROM
and can be evaluated before any address stream is opened. -/
noncomputable def factor (k : Kind) (p l w s m half : ℕ) (t : Tape) : ℕ :=
  let r := outputs k l w s
  let c := inputs k l w s
  romPayloadFactor c r (bytes p r c (matrix k p l w s m half t))

variable {A : Type} {P : A → Type} (rows : Series A) (pay : (a : A) → Series (P a))

@[simp] theorem render_cat {p n q : ℕ} (x : Vector P p n) (y : Vector P p q) :
    render rows pay (catVec x y) = render rows pay x ++ render rows pay y := by
  have left (i : Fin n) (a : A) (j : P a) :
      Fin.addCases (x a j) (y a j) (i.castLE (Nat.le_add_right n q)) = x a j i := Fin.addCases_left _
  simp only [render,catVec,cat,List.ofFn_add,left,Fin.addCases_right]

/-- The ordinary list semantics on a well-formed packed bank. The actual
command runs directly on the tape, including all changes of row order. -/
noncomputable def eval (k : Kind) (p l w s m half : ℕ) (t : Tape) (xs : List Tree) : List Tree :=
  let x : Vector P p (inputs k l w s) := Function.invFun (render rows pay) xs
  render rows pay (applyMatrix (outputs k l w s) (matrix k p l w s m half t) x)

noncomputable def domain (p n : ℕ) (xs : List Tree) : Prop := xs ∈ Set.range (render (p:=p) (n:=n) rows pay)

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary bank semantics for the local commands

Each output slot has its physical label followed by its component lane. Both
orders are the ones used by the ground matrix and the cubic script.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication.Code IntegerMultiplication.Strip Raw
variable {A X : Type} {P : A → Type} (rows : Series A) (pay : (a : A) → Series (P a))
    (key : (a : A) → P a → X) {p l w s m half n : ℕ} (t : Tape)

noncomputable def coords (x : Bank (ZMod (p+1)) (Fin l) X (Fin n)) : Vector P p (l*n) :=
  fun a j => flat fun b => x b (key a j)

noncomputable def bank (x : Bank (ZMod (p+1)) (Fin l) X (Fin n)) : List Tree :=
  render rows pay (coords key x)

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBroadcast
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def regs : ℕ := (RegisterSelect.within_eventually command).exists.choose

end InterchangeROMRepair.Physical.Broadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def pivot (b n j : ℕ) := InterchangeROMAddress.command exists_core.choose (numericSpec b n [(j,j)])

noncomputable def pivotRegs := exists_core.choose_spec.choose
noncomputable def pivotK := exists_core.choose_spec.choose_spec.choose
noncomputable def pivotDegree := exists_core.choose_spec.choose_spec.choose_spec.choose

noncomputable def pivotCost (b n j : ℕ) (h : Header) (hdr input output : Tree) (a : Allowance) : Allowance :=
  let T := headerTime (numericSpec b n [(j,j)]) h pivotK pivotDegree
  let H := (Task.forest id [hdr]).count
  let V := max input.count output.count
  ⟨T + (a.time + 1 + 110 * (H+1)) + 2,
    max ((Tree.fork (send h) input).count + T) (dataSpace V H a.cap),
    max (T+1) (returnSpace H a.depth)⟩

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From three-way comparison marks to the repair ROM mask

A field order can be any permutation of the main comparisons. The committed
bit number for each physical position is an explicit entry in the instruction.
Only a greater-than comparison sets its bit in the little-endian sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

/-- The same three physical marks used by the individual spectral sweep. -/
noncomputable def comparisonMark (a : Fin 3) : Tree :=
  if a = 0 then .atom false else if a = 1 then .atom true else .fork (.atom false) (.atom false)

noncomputable def comparisonTable (positions : List ℕ) :=
  literal ([0,1,2] : List (Fin 3)) positions.length comparisonMark fun w => numeral (maskValue positions w)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableTagged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A sign-indexed matrix lookup in one effective two-register command

A tagged bank word is a pair of its sign code and its complete input stripe.
The command contains a table for each possible sign pattern. It accepts each
physical word in the corresponding correction row, independent of all other
payload positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

noncomputable def tagRows (tag : Tree) (t : List (Tree × Tree)) :=
  t.map fun kv => (Tree.fork tag kv.1, kv.2)

noncomputable def tagged {A : Type} (tags : List A) (enc : A → Tree) (t : A → List (Tree × Tree)) :=
  tags.flatMap fun a => tagRows (enc a) (t a)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three-way finite table for a spectral sweep

The head of a table key is the address comparison. The remaining two
entries are the ordinary residue and its value at the interchanged address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable GeneratorSyntax

/-- The signed word table for one spectral pass. -/
noncomputable def table (p half : ℕ) (inverse : Bool) : List (Tree × Tree) :=
  tagged ([0,1,2] : List (Fin 3)) comparisonMark fun c =>
    literal (List.range (p+1)) 2 numeral fun w =>
      numeralWord [numerator p half inverse c (w.getD 0 0) (w.getD 1 0) % (p+1)]

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTableLanes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def factor (p half : ℕ) (inv : Bool) : ℕ :=
  romPayloadFactor 3 1 (spelledTable (table p half inv))

noncomputable def mark (tag : Ordering) := comparisonMark (comparisonCode tag)

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- One scalar stream of the external lane bank. Each symbol has the ground modulus p+1. -/
noncomputable abbrev row {A D : Type} (rows : Series A) (payload : Series D) {p : ℕ}
    (x : A → D → ZMod (p+1)) :=
  stripe rows fun a => stripe payload fun d => numeral (x a d).val

noncomputable def regs (maskRegs : ℕ) := max maskRegs (max Physical.Broadcast.regs (max pivotRegs 4))

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def bools : Series Bool := Series.fixed [false,true] (by decide) (by decide)

noncomputable def banks (l s : ℕ) := bools.cart (Series.natural (l*s))

noncomputable def compile (a m l s : ℕ) (inv : Bool) (child : ℕ → Cmd) : Cmd :=
  fields (2*(l*s)) child (slots a m inv)

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The program counter used by recursive calls is the exact open parent.
Selecting the executed command per row permits an already decoded leaf
branch and internal branch to share the same contract. -/
noncomputable def Sharp (parent : Cmd) (selected : I → Cmd) (job : Job X) (small full : I → List X)
    (V : I → ℕ) (C H : ℕ) (input output : I → Tree) : Prop :=
  ∀ (i : I) (env : Env) (time data depth : X → ℕ),
    (∀ y ∈ small i ++ full i, ∀ deck base, DeckCap base deck →
      BoundedFits (parent::env) parent (pile 0 (job.issue y) deck) (pile 0 (job.reply y) deck)
        (time y) (base + data y) (depth y)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent::env) (selected i) (pile 0 (input i) deck) (pile 0 (output i) deck)
        (C*V i + ((small i ++ full i).map time).sum)
        (base + max (C*V i + childPeak data (small i))
          (H*(Nat.log 2 (V i)+1) + childPeak data (full i)))
        (max (C*V i + childPeak depth (small i))
          (H*(Nat.log 2 (V i)+1) + childPeak depth (full i)))

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursionOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unscaled stage clocks for a fixed recursive parent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.InterchangeSpace NearSquareRoot.Space NearSquareRoot.InterchangeROMFrame

variable {X : Type} {job : Job X} {parent cmd : Cmd} {sm fu : List X}
    {input output : Tree} {work park returns : ℕ}

/-- A stage may be assembled before its local polynomial has been absorbed
in the record width. Its ambient environment contains the concrete parent. -/
noncomputable def At (parent cmd : Cmd) (job : Job X) (sm fu : List X) (input output : Tree)
    (work park returns : ℕ) : Prop :=
  ∀ env (time data depth : X → ℕ),
    (∀ y ∈ sm ++ fu, ∀ d base, DeckCap base d →
      BoundedFits (parent::env) parent (pile 0 (job.issue y) d) (pile 0 (job.reply y) d)
        (time y) (base+data y) (depth y)) → ∀ d base, DeckCap base d →
      BoundedFits (parent::env) cmd (pile 0 input d) (pile 0 output d)
        (work + ((sm ++ fu).map time).sum)
        (base + max (work + childPeak data sm) (park + childPeak data fu))
        (max (work + childPeak depth sm) (returns + childPeak depth fu))

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
  NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical
  NearSquareRoot.InterchangeROMTable NearSquareRoot.InterchangeSpectralFibre

noncomputable abbrev value {p : ℕ} (x : ZMod p) := numeral x.val

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
  CommonRegisters GeneratorSyntax InterchangeROMRecursion InterchangeAddress Space

attribute [local irreducible] InterchangeROMBank.bank InterchangeROMBank.unbank


noncomputable def wireCost (K C k W b n data : ℕ) :=
  (K+InterchangeROMBank.bankTime b W+InterchangeROMBank.unbankTime b W+2)*
    (8*(C*(W+b+n+1)^k+data+2))

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableCorrection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def checkTable (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) :=
  tagged (List.range (2^m)) numeral fun z => matrixTable (p+1) ii.length (checkRows p s m z t oi ii)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def broadcast (rows : Series A) (payload : (a : A) → Series (P a)) (tag : A → Tree) :=
  stripe rows fun a => stripe (payload a) fun _ => tag a

noncomputable def encodedRow (rows : Series A) (payload : (a : A) → Series (P a))
    (v : (a : A) → P a → ZMod (p+1)) :=
  stripe rows fun a => stripe (payload a) (fun j => numeral (v a j).val)

noncomputable def encodedBank (ii : Series (D × Fin s)) (rows : Series A) (payload : (a : A) → Series (P a))
    (x : D → (a : A) → P a → Fin s → ZMod (p+1)) : List Tree :=
  ii.tab fun u => encodedRow rows payload fun a j => x u.1 a j u.2

noncomputable def kernelFactor (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) :=
  romPayloadFactor (ii.length+1) oi.length (spelledTable (checkTable p s m t oi ii))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def localClock (h bank narrow wide : Tree) (maskTime kernelTime : ℕ) : ℕ :=
  maskTime + kernelTime + 1200 * (h.count+bank.count+narrow.count+wide.count+1)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear local volume and clocks for the packed correction leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

/-- Coefficient of the local record volume, excluding the separately compiled
one-shot compact header reader. -/
noncomputable def linearFactor (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) :=
  kernelFactor p s m t oi ii + 1200*((ii.length+1)*(2*p+8) + 4*(2^m)+9)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting physical selected-field comparison programs

The machine installs the two field positions and radix as literals, projects the
parent header onto the selected pair, and tail-calls a fixed comparison scanner.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeROMAddress Space CommonRegisters RegisterWitness GeneratorSyntax

noncomputable abbrev Params := Tally × Cuts

noncomputable def numeric (b n early late : ℕ) : Params :=
  (tally b,tally early,tally (n-early-1),tally late,tally (n-late-1))

noncomputable def desc (p : Params × Header) : Tally × Header :=
  (p.1.1,one ((p.1.1,p.2),p.1.2))

theorem desc_poly : Poly desc :=
  (by fun_prop : Poly (fun p : Params × Header => p.1.1)).pair
    ((by fun_prop : Poly (fun p : Params × Header => ((p.1.1,p.2),p.1.2))).compose one_poly)

theorem desc_numeric {J : Type} {n : ℕ} (ord : J ≃ Fin n) (P G B : Tape) (b f : ℕ)
    (i j : J) :
    desc (numeric b n (ord i).val (ord j).val,header f P G B) =
      (tally b,header f (preamble ord P G (field b f) (false,i))
        (silence ord G (field b f) (false,i) (true,j))
        (appendix ord G B (field b f) (true,j))) :=
  congrArg (fun h => (tally b,h)) (one_header ord P G B b f i j)

/-- The same projector for all possible physical headers and emitted literals. -/
theorem projection_code :
    ∃ c : Cmd, ∃ M j : ℕ, ∀ z : Params × Header, ∀ env deck,
      Fits env c (pile 0 (send z) deck) (pile 0 (send (desc z)) deck) (M*(size z+1)^j) := by
  obtain ⟨u,⟨j,C,h⟩,c,D,fit⟩ := desc_poly
  refine ⟨c,D*(C+1),j,?_⟩
  intro z env deck
  apply (fit z env deck).mono
  have p : 1 ≤ (size z+1)^j := Nat.one_le_pow _ _ (by omega)
  have b := h z
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (by omega)

noncomputable def projector : Cmd := projection_code.choose

noncomputable def compiled (kernel : Cmd) (q : Params) : Cmd :=
  (Task.prepare 0 (send q)).join ((pack 0).join (projector.join kernel))

theorem uniform_registers (kernel : Cmd) : ∃ R : ℕ, ∀ q, Within R (compiled kernel q) := by
  obtain ⟨R,hR,hp,hk⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    ((RegisterSelect.within_eventually projector).and (RegisterSelect.within_eventually kernel))).exists
  exact ⟨R,fun q => ⟨(prepare_within _).mpr hR,⟨hR,⟨hp,hk⟩⟩⟩⟩

/-- Literal insertion and projection add only a polynomial header setup.
The caller's existing frame is respected by both phases. -/
theorem compiled_bounded (kernel : Cmd) (K d : ℕ) :
    ∃ C D : ℕ, ∀ (q : Params) (h : Header) (v : Tree) (N : ℕ) env deck base,
      DeckCap base deck →
      Fits env kernel (pile 0 (send (desc (q,h))) deck) (pile 0 v deck)
        (K*(N+(size (desc (q,h))+1)^d+1)) →
      let w := C*(N+(size (q,h)+1)^D+1)
      BoundedFits env (compiled kernel q) (pile 0 (send h) deck) (pile 0 v deck)
        w (base+w) w := by
  obtain ⟨M,j,project⟩ := projection_code.choose_spec
  have zsize : Dom (@size (Params × Header) _) size := Dom.base _
  have headerCost : Dom size (fun z : Params × Header =>
      6*size z + M*(size z+1)^j + K*(size (desc z)+1)^d + K + 20) :=
    (((((Dom.const _ 6).mul zsize).add ((Dom.const _ M).mul
      ((zsize.add (Dom.const _ 1)).pow j))).add ((Dom.const _ K).mul
      ((desc_poly.length.add (Dom.const _ 1)).pow d))).add (Dom.const _ K)).add (Dom.const _ 20)
  obtain ⟨D,E,estimate⟩ := headerCost
  refine ⟨E+K,D,?_⟩
  intro q h v N env deck base hd scan
  have emit := Task.fits_prepare 0 (send q) env (pile 0 (send h) deck)
  have pair := fits_pack (send q) (send h) deck 0 env
  have phase := emit.join (pair.join ((project (q,h) env deck).join scan))
  let H := (size (q,h)+1)^D
  let T := 6*size (q,h) + M*(size (q,h)+1)^j + K*(size (desc (q,h))+1)^d + K + 20 + K*N
  have charge := estimate (q,h)
  change _ ≤ E*H at charge
  have total : T ≤ (E+K)*(N+H+1) := by
    simp only [T,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega
  let U := 5*size q + (1 + (M*(size (q,h)+1)^j + K*(N+(size (desc (q,h))+1)^d+1) + 2) + 2) + 2
  change Fits env (compiled kernel q) _ _ U at phase
  have room : size h + U ≤ T := by
    simp only [U,T,Nat.mul_add,Nat.mul_one,size_prod]
    omega
  have fits : BoundedFits env (compiled kernel q) (pile 0 (send h) deck) (pile 0 v deck)
      U (base+T) T := BoundedFits.of_fits phase (fun k => by
        have hc := hd.pile 0 (send h) k
        change (letters (pile 0 (send h) deck) k).length ≤ base+size h at hc
        omega) (by omega)
  exact fits.mono ((Nat.le_add_left U (size h)).trans (room.trans total)) (Nat.add_le_add_left total base) total

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Collecting compiled native comparison stripes

One parked copy of the parent header serves every selected pair. The compiled
list of syntactic ranks determines the physical order of the output stripes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMAddress Space CommonRegisters GeneratorSyntax LoomRegisters

noncomputable def collect (kernel : Cmd) (b n : ℕ) (ranks : List ℕ) : Cmd :=
  seriesCommand (fun j => compiled kernel (numeric b n j j)) ranks

noncomputable def height (b n : ℕ) (h : Header) : ℕ := size (tally b)+4*size (tally n)+size h+5

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev mark (v : Ordering) := InterchangeROMTable.comparisonMark (InterchangeROMTable.comparisonCode v)

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape (counts)

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev parameter (b n j : ℕ) := InterchangeROMMaskCompile.numeric b n j j

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMaskRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Attach a singleton field delimiter to the numeral produced at each address. -/
noncomputable def maskResultTable (pos : List ℕ) := (comparisonTable pos).map fun kv =>
  (kv.1,Tree.fork kv.2 (.atom false))

noncomputable def maskRowsFactor (pos : List ℕ) : ℕ :=
  alignedFactor pos.length 1 (2*RegisterTable.cost (maskResultTable pos))

noncomputable def maskRowFactor (pos : List ℕ) :=
  maskRowsFactor pos + 100 * (RegisterTable.cost (maskResultTable pos)+4) + 3

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskEmit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def price (C D b n m : ℕ) (h : Header) (pos : List ℕ) (N : ℕ) : ℕ :=
  let U := C*(N+(height b n h+1)^D+1)
  (45*size h+U+7)*m + 60*size h + (4*N+2)*m + U + maskRowFactor pos*(N+1) + 20

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable row-linear clock for the persistent repair mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROMRepair InterchangeROMRepair.Physical

noncomputable def factor (C m : ℕ) (pos : List ℕ) :=
  (52+C)*m + 60 + 6*m + C + maskRowFactor pos + 20

noncomputable def linearFactor (C D A b n m : ℕ) (pos : List ℕ) :=
  factor C m pos * (2^(D+1)*((4*b+8*n+24)^(D+1)*A)+2)

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCanonical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-bank correction on the canonical packed repair layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROM

noncomputable def nativeFactor (C E H b a p l s m : ℕ) (t : Raw.Tape) :=
  let idx := Selected.indices l s
  1201*InterchangeROMMaskCompile.linearFactor C E H b (a+m+a) m (List.range m) +
    linearFactor p s m t idx idx

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeVerifiedAtlas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native rectangle layouts and routing programs read from a passing certificate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port StageLedger StageRoute RectangleAtlas Support InterchangeSlots InterchangeStageLift

variable {L B H : Type}
  [DecidableEq L]
  [Fintype L]
  [Fintype B]
  {r : B → Rectangle L}
  {a m b : ℕ}
  (hb : 1 < b)

noncomputable def reverseList (l : List (Lag (Fin (a+m+a)) b)) := l.reverse.map Lag.rewind

open IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic

end Interchange.AddressROM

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

/-- Native pointwise operation at the five table positions of the grouped script. -/
noncomputable def gateNative {f : Frame} (r : Realization f) (p : ℕ) [Fact p.Prime] (lanes : ℕ)
    (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ) :
    (tag : Fin 5) → (r.Boundary (inputBoundary tag) → Fin lanes → ZMod p) →
    r.Boundary (inputBoundary tag+1) → Fin lanes → ZMod p
  | ⟨0,_⟩, x,o,d => StageRoute.partialTable r.rect (fun a => x a d) o
  | ⟨1,_⟩, x,o,d => StageRoute.mixTable r.rect (r.sel true)
      (fun i k : Fin r.rank => (minor i k : ZMod p)) (fun a => x a d) o
  | ⟨2,_⟩, x,o,d => StageRoute.scatterTable r.rect (r.sel false) (fun a => x a d) o
  | ⟨3,_⟩, x,o,d => StageRoute.sumQueries r.rect
      (InterchangeROMRepair.mixerMap (fun i k : Fin lanes => (base i k : ZMod p)))
      (fun j : Fin f.queries => InterchangeROMRepair.mixerMap (fun i k : Fin lanes => (query j i k : ZMod p)))
      x o d
  | ⟨4,_⟩, x,o,d => StageRoute.finishTable r.rect (fun a => x a d) o

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

end InterchangeROMStageTable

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
open InterchangeROMStage FlatAtlas RectangleAtlas InterchangeROMRepair

variable {j threshold : ℕ} {x : Data}

noncomputable def rowSel (h : Valid j threshold x) : Fin x.rank → Fin x.labels :=
  NumericMinor.selected x.row h.2.2.1.1

noncomputable def colSel (h : Valid j threshold x) : Fin x.rank → Fin x.labels :=
  NumericMinor.selected x.col h.2.2.1.2.1

theorem minor_lengths (h : Valid j threshold x) : x.row.length = x.rank ∧ x.col.length = x.rank := by
  obtain ⟨_,_,_,_,_,_,_,hr,hc⟩ := h.1
  exact ⟨hr,hc⟩

theorem radix_gt_one (h : Valid j threshold x) : 1 < x.b := h.1.2.2.1.one_lt

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTablePhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def bytes (c : Parameters) (t : Frame.Table) : SpellingTable :=
  spelledTable (matrixTable c.2.1 (expandRoles t.2.1 c.2.2.1).length (gateMatrix c t))

noncomputable def charge (c : Parameters) (t : Frame.Table) (recordCount width : ℕ) : ℕ :=
  romPayloadFactor (t.2.1.length*c.2.2.1) (t.2.2.length*c.2.2.1) (bytes c t) *
    (recordCount*(width+1)+1)

end InterchangeROMStageTable

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMStageTable

/-- Physical tree for the scalar lane bank at a native stage boundary. Its
serialized list is the boundary's enumeration followed by ascending lane indices. -/
noncomputable def Tape {f : Frame} (r : Realization f) (n lanes : ℕ)
    (x : r.Boundary n → Fin lanes → Tree) : Tree :=
  stripe (scalarOrder r n lanes) fun z => x z.1 z.2

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolume
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of a rendered interchange bank on bounded-width packed records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStage InterchangeROMStageTable InterchangeROMTable

/-- The live runtime quantities are the header and the number of payload entries,
including a delimiter for each physical address. -/
noncomputable def mass (header : Tree) (records width : ℕ) : ℕ :=
  header.count + records*(width+1) + 1

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of the selected correction instruction on its two packed banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port Space
  InterchangeROMAddress InterchangeROM Interchange.Template

noncomputable def correctFactor (C E H : ℕ) (x : Data) :=
  2*Correction.nativeFactor C E H x.b x.a x.modulusIndex x.labels (checks x) x.m x.repair

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform local time and space in the physical bank volume -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROM
  InterchangeROMStageVolume Raw

/-- This coefficient is computed from the static table and the encoded arity. -/
noncomputable def costFactor (k : Kind) (p l w s m half : ℕ) (t : Tape) : ℕ :=
  inputs k l w s * (2*(p+1)+2) + 99 + factor k p l w s m half t

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalActual
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing an ordinary transition on a ragged physical bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM Space Raw

/-- Largest of the five constants for the fixed local operations. -/
noncomputable def localFactor (p l w s m half : ℕ) (t : Tape) : ℕ :=
  let c k := costFactor k p l w s m half t
  max (c .duplicate) (max (c .extract) (max (c .restore) (max (c .copyCube) (c .finish))))

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedCaseRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native repair release from four typed physical passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims Space InterchangeROM InterchangeAddress Interchange.Template
  InterchangeROMStageVolume Interchange.StageScript InterchangeSpectralFibre

noncomputable def ordinaryFactor (x : Data) := LocalTable.Lift.localFactor x.modulusIndex x.labels
  (rows x) (checks x) x.m (Selected.half x) x.repair

end InterchangeROMRepair.Physical.Selected

end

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

noncomputable def wireSize (h u v mark tags out : Tree) : ℕ :=
  h.count + u.count + v.count + mark.count + tags.count + out.count + 1

noncomputable def pivotLocal (b n j : ℕ) (h : Header) (hdr u v : Tree) : ℕ :=
  headerTime (numericSpec b n [(j,j)]) h pivotK pivotDegree +
    110 * ((Task.forest id [hdr]).count + 1) + (send h).count + u.count + v.count + 10

end InterchangeROMRepair.Sweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def scanRate (p half : ℕ) (inv : Bool) : ℕ :=
  (Physical.Broadcast.factor+10002)*(2*p+11)+SweepTable.factor p half inv

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPriceHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Descriptor := InterchangeROMMaskCompile.Params × Header

noncomputable def singletonSpec (q : Descriptor) : InterchangeROMAddress.Spec := (q.1.1,[q.1.2])

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intermediate semantic banks of the eleven-stage rectangle script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage.Frame.Realization
open Interchange StageRoute StageScript InterchangeROMStageTable InterchangeROMRepair

variable {g : Frame} (r : Realization g) {X : Type}

variable (p lanes : ℕ) [Fact p.Prime]
  (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ)

noncomputable def wideGate :
    (tag : Fin 5) → (r.Boundary (inputBoundary tag) → Fin lanes → ZMod p) →
        r.Boundary (inputBoundary tag+1) → Fin lanes → ZMod p
  | 0 => partialTable r.rect
  | 1 => mixTable r.rect (r.sel true) (fun i k : Fin r.rank => (minor i k : ZMod p))
  | 2 => scatterTable r.rect (r.sel false)
  | 3 => sumQueries r.rect (mixerMap (fun i k : Fin lanes => (base i k : ZMod p)))
      (fun q : Fin g.queries => mixerMap (fun i k : Fin lanes => (query q i k : ZMod p)))
  | 4 => finishTable r.rect

noncomputable def point (tag : Fin 5) (v : r.Boundary (inputBoundary tag) → X → Fin lanes → ZMod p)
    (u : r.Boundary (inputBoundary tag+1)) (a : X) :=
  r.wideGate p lanes minor base query tag (fun k => v k a) u

end InterchangeROMStage.Frame.Realization

end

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

/-- Time and space coefficient for a single generated literal matrix. -/
noncomputable def gateFactor (c : Parameters) (tag : Fin 5) : ℕ :=
  let t := c.1.gate tag (inputBoundary tag)
  romPayloadFactor (t.2.1.length*c.2.2.1) (t.2.2.length*c.2.2.1) (bytes c t)

/-- A positive majorant computed from all five gate descriptions. -/
noncomputable def gateMax (c : Parameters) : ℕ := (∑ tag : Fin 5, gateFactor c tag) + 1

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

/-- This one coefficient bounds the local steps, resident data and return depth
of any instruction, before charging its child movements. -/
noncomputable def localFactor (c : Parameters) :=
  ((slotMax c+2)*160+172)*packetFactor c + gateMax c + 95

/-- Eleven instructions, eleven program joins and one final pass. -/
noncomputable def stageFactor (c : Parameters) := 11*localFactor c + 23

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixError
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding a common-denominator complex accumulator

A fixed dyadic row can first be accumulated exactly on Gaussian integers. Dropping the
common denominator bits truncates each signed component toward zero, so only one rounding
error per output record occurs, independently of the number of summands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication

/-- Componentwise truncation after dropping denominator bits cannot overflow a record
whose integer width accommodates the magnitude before truncation. -/
theorem divA_fits (d w : ℕ) (z : Grid.Cell)
    (h : ‖Grid.toC z / (2 : ℂ)^d‖ < (2 : ℝ)^w) : Grid.focus w (Grid.divA d z) := by
  have hnorm : ‖Grid.toC z‖ / (2 : ℝ)^d < (2 : ℝ)^w := by
    simpa only [norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] using h
  apply Grid.short _ _ hnorm
  exact ⟨(Grid.slash_limit d z.re).trans
      (div_le_div_of_nonneg_right (Grid.into z).1 (by positivity)),
    (Grid.slash_limit d z.im).trans
      (div_le_div_of_nonneg_right (Grid.into z).2 (by positivity))⟩

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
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

theorem natScale_easy (n : ℕ) : Easy (natScale n) :=
  Easy.fst.pair (Bits.easy_scale n Easy.snd)

theorem whole_natScale (n : ℕ) (s : Grid.S) :
    Grid.whole (natScale n s) = n * Grid.whole s := by
  simp only [Grid.whole, natScale, Bits.scale_exact, Nat.cast_mul]
  ring

theorem signedScale_easy (c : ℤ) : Easy (signedScale c) := by
  cases c with
  | ofNat n => exact natScale_easy n
  | negSucc n => exact (natScale_easy _).compose Grid.easy_neg

theorem whole_signedScale (c : ℤ) (s : Grid.S) :
    Grid.whole (signedScale c s) = c * Grid.whole s := by
  cases c with
  | ofNat n => exact whole_natScale n s
  | negSucc n => simp only [signedScale, Grid.neg_r, whole_natScale, Int.negSucc_eq, neg_mul, Nat.cast_succ]

theorem scaleRecord_easy (c : ℤ) : Easy (scaleRecord c) :=
  (Easy.fst.compose (signedScale_easy c)).pair (Easy.snd.compose (signedScale_easy c))

theorem content_scaleRecord (c : ℤ) (x : Grid.Coef) :
    Grid.content (scaleRecord c x) = c • Grid.content x := by
  apply QuadraticAlgebra.ext <;> simp [Grid.content, scaleRecord, whole_signedScale]

theorem content_zeroRecord : Grid.content zeroRecord = 0 := by
  apply QuadraticAlgebra.ext <;> simp [Grid.content, zeroRecord, Grid.whole]

theorem sumRecords_easy {X : Type*} [Codec X] {i : ℕ} (v : Fin i → X → Grid.Coef)
    (hv : ∀ j, Easy (v j)) : Easy (fun z => sumRecords (fun j => v j z)) := by
  induction i with
  | zero => simpa [sumRecords] using (Easy.const zeroRecord : Easy (fun _ : X => zeroRecord))
  | succ i ih =>
    simp only [sumRecords, List.ofFn_succ, List.foldr_cons]
    exact ((hv 0).pair (ih (fun j => v j.succ) (fun j => hv _))).compose Grid.facile_G

theorem accumulateRow_easy {i : ℕ} (r : Fin i → Coefficient) :
    Easy (accumulateRow r) := by
  apply sumRecords_easy
  intro j
  exact (((Easy.identity.pair (Easy.const (tally j.val))).compose
    (Iter.facile (([], []) : Dusk.Pair))).compose Grid.disp_easy).compose (scaleRecord_easy _)

theorem mixMarked_easy {i o : ℕ} (c : Fin o → Fin i → Coefficient) : Easy (mixMarked c) := by
  apply Toom.easy_ofFn
  intro b
  exact (Easy.fst.pair (((Easy.const (tally (denom (c b)))).pair
    (Easy.snd.compose (accumulateRow_easy (c b)))).compose Grid.rest_easy)).compose
      (Grid.fit_easy.compose Grid.spell_easy)

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The chosen command runs with arbitrary parked trees and arbitrary
environments, at a constant independent of the packet and its rulers. -/
noncomputable def Sound (c : Cmd) (key : H → Rulers) (i o : ℕ) (f : RowFunction) : Prop :=
  ∃ C, ∀ z env, Fits.value env c 0 (send z) (send (answer key i o f z)) (C*(expense key z+1))

open _root_.OAI.Computability.NearSquareRoot.KernelPassMixBanks (finish_eq)
open _root_.OAI.Computability.NearSquareRoot.KernelPassMixBanks (size_replicate)

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the normalized scale pass to one physical row bank

Leading spectator positions repeat the whole table, and trailing positions
repeat each table entry. The records for different spectator positions are
independent. At each address a finite tag selects a fixed dyadic operation on
one complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleBank
open IntegerMultiplication Code KernelPass
open KernelScaleStream (singleColumns tag )
open KernelScaleSpectator (expand)

variable {a q : ℕ} {I F : Type} (L : Layout a I F)

noncomputable def tags (test : Column (a+1) → Fin q → ZMod 2) (i : I) :=
  (KernelSelector.addressColumns a (2*L.h i)).map (tag test)

end KernelScaleBank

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

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

noncomputable def reindex (u : X → U) : KernelScaleBank.Layout a X F where
  h := L.h ∘ u
  prefixCount := L.prefixCount ∘ u
  suffixCount := L.suffixCount ∘ u
  prefix_pos t := L.prefix_pos (u t)
  suffix_pos t := L.suffix_pos (u t)
  rows := L.rows ∘ u
  coord t := L.coord (u t)
  address_order t := L.address_order (u t)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness of a generated matrix mixer in the recursive stream grammar

The command runs on the full routed packet, keeping its recursion descriptor.
The clock for physically replicating the width ruler fits the local arena,
so the same command also admits bounded live data and return stacks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshContext
open KernelPass KernelPass.ComputableSyntax KernelPassMix

variable {U F X D H : Type} [Codec H] [Codec D] {a i o : ℕ}

/-- The two arithmetic rulers are the first two fields of the grid header. -/
noncomputable def routeKey (D : Type) (h : PhysicalWalshGrid.Header × D) : Rulers := h.1.1

end KernelEffectiveMixBank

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

noncomputable def packed {w : ℕ} (r : Fin i → Coefficient) (x : Fin i → Dusk.Grain w) : Dusk.Grain w :=
  Grid.wrapMap w (Grid.content (Grid.fit (tally (w+1), Grid.rest (tally (denom r),
    accumulateRow r (List.ofFn (fun j => Dusk.mark (x j)))))))

theorem packed_eq {w : ℕ} (c : Fin o → Fin i → Coefficient) (x : Fin i → Dusk.Grain w) :
    mixMarked c (tally (w+1),List.ofFn fun j => Dusk.mark (x j)) =
      List.ofFn (fun b => Dusk.mark (packed (c b) x)) := by
  apply congrArg List.ofFn
  funext b
  exact Grid.spellG _ (Grid.fit_r _ _)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseField
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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

noncomputable def blocks {P B w : ℕ} (x : Field P B w) (g : Fin P) (j : Fin 4) :=
  List.ofFn fun b => Dusk.mark (x g j b)

noncomputable def lanes {P B w : ℕ} (x : Field P B w) := ChildLanes.rows (List.finRange P) (blocks x)

theorem streamed {P B w : ℕ} (x : Field P B w) :
    ChildLanes.stream (List.finRange P) (blocks x) = flat x := stream_rect _

theorem banked {P B w : ℕ} (x : Field P B w) :
    markedBank (List.finRange (P*B)) (fun a j => x a.divNat j a.modNat) = lanes x := by
  unfold lanes blocks
  rw [rows_rect]
  simp [markedBank, MixBankLayout.bank, ← List.ofFn_eq_map]

theorem laneRuler {P B w : ℕ} (x : Field P B w) :
    ruler ((lanes x).headD []) = tally (P*B) := by
  unfold lanes blocks
  rw [rows_rect, List.ofFn_succ, List.headD_cons]
  simp [ruler,tally,Function.comp_def]

theorem flat_size {P B w : ℕ} (x : Field P B w) : size (flat x) ≤ P*4*B*(4*(w+1)+4)+1 :=
  PhysicalWalshBank.size_rows_le _ (4*(w+1)+3) (fun _ => (Dusk.volume _).le)

theorem lanes_size {P B w : ℕ} (x : Field P B w) : size (lanes x) ≤ 4*(P*B*(4*(w+1)+4)+2)+1 :=
  size_rows_rect _ (4*(w+1)+3) (fun _ _ _ => (Dusk.volume _).le)

variable {I : Type} (P B w : I → ℕ) (x : (t : I) → Field (P t) (B t) (w t))

theorem fieldPass (y : (t : I) → Field (P t) (B t) (w t))
    (eq : ∀ t g b, mixMarked coeff (tally (w t+1),List.ofFn (fun j => Dusk.mark (x t g j b))) =
      List.ofFn (fun j => Dusk.mark (y t g j b))) :
    Task (fieldVolume P B w)
      (fun t => send (fieldHeader P B w t, flat (x t)))
      (fun t => send (fieldHeader P B w t, flat (y t))) := by
  let cuts t := (tally (P t), tally (B t))
  let word t := tally (w t+1)
  let n t := tally (P t*B t)
  let l t := List.finRange (P t)
  have lengths (t : I) (g : Fin (P t)) (j : Fin 4) : (blocks (x t) g j).length = B t := List.length_ofFn
  have lengths' (t : I) (g : Fin (P t)) (j : Fin 4) : (blocks (y t) g j).length = B t := List.length_ofFn
  have first := before_easy.on (fun t => (fieldHeader P B w t, flat (x t)))
  have sl := (ChildLanes.splitTask l (fun t => blocks (x t)) B (fun t g _ j => lengths t g j)).forget.left
    (fun t => send (word t))
  simp only [l,List.length_finRange, streamed] at sl
  have setup := mix_setup.on (fun t => ((cuts t,lanes (x t)),word t))
  simp only [prepareMix,laneRuler] at setup
  have mixing := (KernelPassMixBanks.bounded_mixBanks_header ([],[]) ([],[]) (mixMarked coeff)
    (mixMarked_easy coeff) (fun t => List.finRange (P t * B t)) w
    (fun t a j => Dusk.mark (x t a.divNat j a.modNat)) (fun t a j => Dusk.mark (y t a.divNat j a.modNat)) 7
    (fun t a _ j => by rw [Dusk.volume]; omega) (fun t a _ => eq t a.divNat a.modNat)).forget.left
    (fun t => send (cuts t))
  change Task (fun t => ((List.finRange (P t*B t)).length + 1)*(w t+1))
    (fun t => .fork (send ((tally (List.finRange (P t*B t)).length, word t),
      markedBank (List.finRange (P t*B t)) (fun a j => x t a.divNat j a.modNat))) (send (cuts t)))
    (fun t => .fork (send ((tally (List.finRange (P t*B t)).length, word t),
      markedBank (List.finRange (P t*B t)) (fun a j => y t a.divNat j a.modNat))) (send (cuts t))) at mixing
  simp only [List.length_finRange, banked] at mixing
  have back := restore_easy.on (fun t => (((n t,word t),lanes (y t)),cuts t))
  have mg := (ChildLanes.mergeTask l (fun t => blocks (y t)) B (fun t g _ j => lengths' t g j)).forget.left
    (fun t => send (word t))
  simp only [l, List.length_finRange, streamed] at mg
  have last := after_easy.on (fun t => ((cuts t,flat (y t)),word t))
  have chain := (((((first.compose sl).compose setup).compose mixing).compose back).compose mg).compose last
  apply chain.bound 224
  intro t
  have h₁ := flat_size (x t)
  have h₂ := lanes_size (x t)
  have h₃ := flat_size (y t)
  have h₄ := lanes_size (y t)
  change size (fieldHeader P B w t,flat (x t)) + (size (flat (x t))+_) + _ + _ + _ + _ + _ + 1 ≤ _
  simp only [fieldHeader, fieldVolume, cuts, word, n, size_prod,
    size_tally, tally_length]
  have h₅ := h₄
  change size (ChildLanes.rows (List.finRange (P t)) (blocks (y t))) ≤ _ at h₅
  ring_nf at *
  omega

/-- The physical result on every record, including accumulators outside the
range used in the later accuracy proof. -/
noncomputable def storedBase {P B w : ℕ} (x : Field P B w) : Field P B w :=
  fun g j b => PhysicalWalshGrid.packed (coeff j) (fun a => x g a b)

theorem boundedPass (y : (t : I) → Field (P t) (B t) (w t))
    (run : Task (fieldVolume P B w) (fun t => send (fieldHeader P B w t,flat (x t)))
      (fun t => send (fieldHeader P B w t,flat (y t)))) :
    Space.BoundedTask (fieldVolume P B w) (fieldVolume P B w)
      (fun t => send (fieldHeader P B w t, flat (x t))) (fun t => send (fieldHeader P B w t,flat (y t))) := by
  apply (Space.BoundedTask.of_time run).bound 1 45
  · simp
  · intro t
    have sz := flat_size (x t)
    change size (fieldHeader P B w t,flat (x t)) + _ + 1 ≤ _
    simp only [fieldHeader,fieldVolume,size_prod,size_tally,tally_length]
    ring_nf at *
    omega

/-- Unconditional base command for recursion on arbitrary stored arrays. -/
theorem fieldStoredBounded : Space.BoundedTask (fieldVolume P B w) (fieldVolume P B w)
    (fun t => send (fieldHeader P B w t, flat (x t)))
    (fun t => send (fieldHeader P B w t, flat (storedBase (x t)))) :=
  boundedPass P B w x _ (fieldPass P B w x _ fun _ _ _ => PhysicalWalshGrid.packed_eq coeff _)

/-- Natural-number interface to the unconditional leaf, used by the recursive
interpreter. Only indices less than `P*4*B` are serialized. -/
noncomputable def storedAt {w : ℕ} (B : ℕ) (r : ℕ → Dusk.Grain w) (n : ℕ) : Dusk.Grain w :=
  PhysicalWalshGrid.packed (coeff ⟨n / B % 4, Nat.mod_lt _ (by decide)⟩)
    (fun j => r ((n / B / 4 * 4 + j.val) * B + n % B))

noncomputable def fromOrdinal {P B w : ℕ} (r : ℕ → Dusk.Grain w) : Field P B w :=
  fun g j b => r ((g.val*4 + j.val)*B + b.val)

theorem flat_natural {P B w : ℕ} (r : ℕ → Dusk.Grain w) :
    flat (fromOrdinal (P := P) (B := B) r) = (List.range (P*4*B)).map (Dusk.mark ∘ r) := by
  apply List.ext_getElem
  · simp [flat]
  · intro n h₁ h₂
    simp only [flat, List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp_apply]
    change Dusk.mark (r ((n/B/4*4+n/B%4)*B+n%B)) = Dusk.mark (r n)
    rw [Nat.div_add_mod', Nat.div_add_mod']

theorem stored_natural {P B w : ℕ} (r : ℕ → Dusk.Grain w) :
    flat (storedBase (fromOrdinal (P := P) (B := B) r)) =
      (List.range (P*4*B)).map (Dusk.mark ∘ storedAt B r) := by
  apply List.ext_getElem
  · simp [flat]
  · intro n h₁ h₂
    simp only [flat, List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp_apply]
    rfl

/-- The physically ordered array form of the base transform. The `n`th output
reads its four inputs at fixed suffix and prefix and at all four digit values. -/
theorem ordinalStoredBounded (r : (t : I) → ℕ → Dusk.Grain (w t)) :
    Space.BoundedTask (fieldVolume P B w) (fieldVolume P B w)
      (fun t => send (fieldHeader P B w t,(List.range (P t*4*B t)).map (Dusk.mark ∘ r t)))
      (fun t => send (fieldHeader P B w t,(List.range (P t*4*B t)).map (Dusk.mark ∘ storedAt (B t) (r t)))) := by
  simpa only [stored_natural,flat_natural] using fieldStoredBounded P B w (fun t => fromOrdinal (r t))

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open Matrix Kronecker KernelPass IntegerMultiplication SynchronizedPadding PhysicalWalsh.ChildLanes

noncomputable section

noncomputable def digitKernel : Matrix (Fin 4) (Fin 4) ℂ := fun i j => pairEntry (bits i) (bits j)

theorem digit_unitary : digitKernelᴴ * digitKernel = 1 := by
  let M := tensorMatrix (fun _ : Fin 2 => SynchronizedPair.walsh)
  let e : Fin 4 ≃ (Fin 2 → Fin 2) := (finFunctionFinEquiv (m:=2) (n:=2)).symm
  have he : digitKernel = M.submatrix e e := by
    ext i j
    exact pairEntry_complex _ _
  have hw : SynchronizedPair.walshᴴ = SynchronizedPair.walsh := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SynchronizedPair.walsh, conjTranspose_apply]
  have hh : Mᴴ*M = 1 := tensorMatrix_unitary _ (fun _ => by rw [hw, SynchronizedPair.walsh_sq])
  rw [he,conjTranspose_submatrix,submatrix_mul_equiv,hh,submatrix_one_equiv]

/-- The normalized two-bit layer in the original flat address coordinates. -/
noncomputable def fieldKernel (P B : ℕ) : Matrix (Fin (P*4*B)) (Fin (P*4*B)) ℂ :=
  (digitKernel ⊗ₖ (1 : Matrix (Fin (P*B)) (Fin (P*B)) ℂ)).submatrix
    (laneEquiv P 4 B) (laneEquiv P 4 B)

theorem field_unitary (P B : ℕ) : (fieldKernel P B)ᴴ * fieldKernel P B = 1 := by
  rw [fieldKernel,conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
    conjTranspose_one,← mul_kronecker_mul,digit_unitary,one_mul,one_kronecker_one,submatrix_one_equiv]

end
end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshMint
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

namespace Mint

/-- Small fields can be emitted directly. -/
theorem of_has {f : I → A} (hf : r.Has f) : Mint r f := by
  obtain ⟨b,db,cmd⟩ := hf
  exact ⟨b, db, cmd.mono (fun _ => Nat.le_add_right ..)⟩

end Mint
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

theorem child_divisible {A W : ℕ} (s : Shape) (a : Fin A) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) : W^(descend A W a s).level ∣ (descend A W a s).pref := by
  change W^(s.level-1) ∣ groups W s * _
  apply dvd_mul_of_dvd_left _ _
  rw [groups_eq_div hl hd]
  apply Nat.dvd_div_of_mul_dvd
  rwa [← pow_succ', Nat.sub_add_cancel hl]

/-- Inactive slots stay complete spectators when restricting to one active slot. -/
theorem child_count {A W : ℕ} (s : Shape) (a : Fin A) (hl : 0 < s.level) :
    count A (descend A W a s) = groups W s * inner A s := by
  have h := a.isLt
  have axes : a.val + 1 + (A-1-a.val) = A := by omega
  have size : a.val*grow A (s.level-1) + grow A (s.level-1) + (A-1-a.val)*grow A (s.level-1) = grow A s.level := by
    rw [← Nat.succ_mul, ← Nat.add_mul, axes, grow, grow]
    rw [Nat.mul_left_comm A 2, ← pow_succ', Nat.sub_add_cancel hl]
  change (groups W s * 2^(a.val * _)) * (2^(grow A (s.level-1)) * (2^((A-1-a.val)*_) * s.suff)) = _
  rw [show groups W s * 2^(a.val * grow A (s.level-1)) *
      (2^grow A (s.level-1)*(2^((A-1-a.val)*grow A (s.level-1))*s.suff)) =
      groups W s*((2^(a.val*grow A (s.level-1))*2^grow A (s.level-1))*2^((A-1-a.val)*grow A (s.level-1))*s.suff) by ring,
    ← pow_add, ← pow_add, size]
  rfl

/-- The recursive command sees exactly one `W`th of the parent records. -/
theorem volume_split {A W : ℕ} (s : Shape) (a : Fin A) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) :
    W * count A (descend A W a s) = count A s := by
  rw [child_count _ _ hl, ← Nat.mul_assoc, Nat.mul_comm W, groups_mul hl hd]; rfl

end PhysicalWalshNode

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

/-- Exactly the serialized compact input size. -/
noncomputable def scale (A : ℕ) (s : Shape) := size (wire A s)

noncomputable def regime (A : ℕ) : Regime Shape := ⟨scale A, send ∘ wire A, Dom.base _⟩

variable (A W : ℕ)

theorem descriptor : (regime A).Has (wire A) := (regime A).self

theorem recordWidth : Realizes (regime A) (fun s => s.w+1) :=
  (descriptor A).ez (Easy.fst.compose (Easy.snd.compose Easy.snd))

theorem pref : Figure (regime A) Shape.pref :=
  ⟨_,(descriptor A).ez (Easy.snd.compose Easy.fst),fun s => binary_value s.pref⟩

theorem suff : Figure (regime A) Shape.suff :=
  ⟨_,(descriptor A).ez (Easy.snd.compose Easy.snd),fun s => binary_value s.suff⟩

/-- Serialize a polynomial-bit natural in its canonical, unpadded binary field. -/
theorem toBinary {I : Type} {r : Regime I} {f : I → ℕ} (hf : Figure r f) :
    r.Has (binary ∘ f) := hf.phrase_ (hf.added (Figure.natural 1)).short_log (fun i => below_power (f i))

theorem base_mint : Mint (regime A) baseHeader :=
  ((Mint.tally (pref A)).pair (Mint.tally (suff A))).pair (Mint.of_has (recordWidth A))

/-- Rulers consumed by `PhysicalWalsh.ChildLanes.splitTask` and `.mergeTask`. -/
noncomputable def cuts (s : Shape) := (tally (groups W s), tally (inner A s))

theorem inner_pos (A : ℕ) (s : Shape) : 0 < inner A s :=
  Nat.mul_pos (by positivity : 0 < 2^grow A s.level) s.suff_pos

theorem left_le_count (A : ℕ) (s : Shape) : s.pref ≤ count A s :=
  Nat.le_mul_of_pos_right _ (inner_pos A s)

theorem inner_le_count (A : ℕ) (s : Shape) : inner A s ≤ count A s :=
  Nat.le_mul_of_pos_left _ s.pref_pos

/-- Supply the two strided-base grouping rulers and the fixed-width ruler. -/
theorem base_bounded : ∃ d C : ℕ,
    let b s := C*(scale A s+1)^d + (count A s+s.w+1)
    Space.BoundedTask b b (send ∘ wire A) (send ∘ baseHeader) := by
  obtain ⟨d,C,h⟩ := (base_mint A).bounded
  have sizeBound (s : Shape) : size (baseHeader s) ≤ 6*(count A s + s.w+1)+5 := by
    have hp := left_le_count A s
    have hs : s.suff ≤ count A s :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^grow A s.level)).trans (inner_le_count A s)
    simp only [baseHeader,size_prod,size_tally,tally_length]; omega
  refine ⟨d,C,?_⟩
  apply h.bound 10 10 <;> intro s <;> have := sizeBound s <;> change
    C*(scale A s+1)^d + size (baseHeader s) + 1 ≤ 10*(C*(scale A s+1)^d+(count A s+s.w+1)+1) <;> omega

end PhysicalWalshNode.Header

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

noncomputable abbrev Parent := PhysicalWalshGrid.Header × Header.Wire

/-- Record bit volume plus one complete word for an empty intermediate list. -/
noncomputable def volume (A : ℕ) (s : Shape) := (count A s+1)*(s.w + grow A s.level + 1)

noncomputable def expose {R : Type} (dummy : R) (p : Parent × List R) :=
  (p.1.2, p.2.headD dummy, p.1)

noncomputable def tagRow {R : Type} (p : (Bool × Header.Wire) × R × Parent) :=
  ((p.1.1,(p.1.2,p.2.1)),p.2.2)

noncomputable def replaceRow {R : Type} (p : (Header.Wire × R) × Parent) :=
  (p.2, [p.1.2])

end PhysicalWalshNode.ChildAdapter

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

noncomputable def descriptor (t : World) := Header.wire (t.a+1) t.shape

noncomputable def input (t : World) := (params (t.a+1) t.W t.axis.val, descriptor t)

noncomputable def child (t : World) := descend (t.a+1) t.W t.axis t.shape

noncomputable def tag (t : World) := (decide (0 < (child t).level), Header.wire (t.a+1) (child t))

noncomputable def regime : Regime World := ⟨size ∘ input,send ∘ input, Dom.base _⟩

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source specialization of the recursive descriptor command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Strip PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

noncomputable def ConfiguredWith {H : Type} [Codec H] (f : World → H) (d : ℕ) (c : Control → Cmd) : Prop :=
  ∀ (a W : ℕ) (axis : Fin (a+1)), ∃ C : ℕ, ∀ (s : Shape),
    let t := (⟨a,W,axis,s⟩ : World)
    (∀ env r, Fits env (c (a+1,W,axis.val)) (pile 0 (send (Header.wire (a+1) s)) r)
      (pile 0 (send (f t)) r) (C*(Header.scale (a+1) s+1)^d)) ∧
      size (f t) ≤ C*(Header.scale (a+1) s+1)^d

noncomputable abbrev Configured := ConfiguredWith tag

end PhysicalWalshCompileChild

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

/-- Unary layout scans charge actual record volume; descriptor-only arithmetic
is polynomial in the compact input size. -/
noncomputable def allowance (A d : ℕ) (s : Shape) : ℕ :=
  (count A s+1)*(grow A s.level+s.w+1) + (Header.scale A s+1)^d

/-- A child keeps its record width, transforms exactly one shorter slot, and
has one whole parent lane as its input. -/
noncomputable def childShape (A W : ℕ) (s v : Shape) : Prop :=
  0 < s.level ∧ W^s.level ∣ s.pref ∧ ∃ i : Fin A, v = descend A W i s

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The physical control constants are read directly from the parameter
record used by the template compiler, including its decoded row width. -/
noncomputable def rawControl (e : Raw × Op) : Control :=
  (e.1.1, ((ComputableSyntax.Shape.algebra e.1.1).parse e.1.2).1.1, arg e.2 0)

end PhysicalWalshCompileChild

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

noncomputable def offset (i : Fin A) (s : Shape) (t : ℕ) := (A-1-i.val)*slotWidth A s+t

noncomputable def low (i j : Fin A) (s : Shape) (t : ℕ) := min (A-1-i.val) (A-1-j.val)*slotWidth A s+t
noncomputable def high (i j : Fin A) (s : Shape) (t : ℕ) := max (A-1-i.val) (A-1-j.val)*slotWidth A s+t

noncomputable def pref (W : ℕ) (i j : Fin A) (s : Shape) (t : ℕ) :=
  groups W s * 2^(A*slotWidth A s-(high i j s t+1))
noncomputable def gap (i j : Fin A) (s : Shape) (t : ℕ) := 2^(high i j s t-(low i j s t+1))
noncomputable def suff (i j : Fin A) (s : Shape) (t : ℕ) := 2^(low i j s t)*s.suff

noncomputable def compact (W : ℕ) (i j : Fin A) (s : Shape) (t : ℕ) : Words :=
  (Header.binary (pref W i j s t), Header.binary (gap i j s t), Header.binary (suff i j s t))

theorem offset_lt (i j : Fin A) (s : Shape) {t : ℕ} (ht : t < slotWidth A s) :
    high i j s t < A*slotWidth A s := by
  have hm : max (A-1-i.val) (A-1-j.val)+1 ≤ A := by have := i.isLt; omega
  have ht' := Nat.mul_le_mul_right (slotWidth A s) hm
  rw [Nat.succ_mul] at ht'
  unfold high; omega

theorem low_lt_high {i j : Fin A} (ne : i ≠ j) (s : Shape) (t : ℕ) : low i j s t < high i j s t := by
  have h : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have different : min (A-1-i.val) (A-1-j.val) < max (A-1-i.val) (A-1-j.val) := by omega
  have pos : 0 < slotWidth A s := Nat.mul_pos (by decide) (pow_pos (by omega) _)
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right different pos) _

/-- The factored pass accounts for every address on the lane, once. -/
theorem gate_count (W : ℕ) {i j : Fin A} (ne : i ≠ j) (s : Shape) (hs : 0 < s.level) (t : Fin (slotWidth A s)) :
    pref W i j s t * 2 * gap i j s t * 2 * suff i j s t = groups W s * inner A s := by
  have lo := low_lt_high ne s t
  have hi := offset_lt i j s t.isLt
  have e : A*slotWidth A s-(high i j s t+1)+1+(high i j s t-(low i j s t+1))+1+low i j s t =
      A*slotWidth A s := by omega
  have level : A*slotWidth A s = grow A s.level := by
    unfold slotWidth grow
    rw [Nat.mul_left_comm A 2, ← pow_succ',Nat.sub_add_cancel hs]
  calc
    _ = groups W s * (2^(A*slotWidth A s-(high i j s t+1)) * 2^1 * 2^(high i j s t-(low i j s t+1))
      * 2^1 * 2^(low i j s t) * s.suff) := by unfold pref gap suff; ring
    _ = _ := by simp only [← pow_add,inner]; rw [e,level]

end PhysicalWalshNode.ElementarySchedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two high windows in the dyadically extended Walsh lane -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Carry Staff
open ElementarySchedule (slotWidth)

variable {A W : ℕ}

noncomputable def reserve (D A : ℕ) (s : Shape) := min (slotWidth A s) (Controlled.payloadBits D (Header.scale A s))

noncomputable def geometry (W : ℕ) (i j : Fin A) (s : Shape) (c : ℕ) : Geometry :=
  ⟨Nat.clog 2 (groups W s) + min i.val j.val * slotWidth A s,
   (max i.val j.val - min i.val j.val - 1) * slotWidth A s+c, slotWidth A s-c⟩

noncomputable def trailBits (i j : Fin A) (s : Shape) (c : ℕ) :=
  (A-1-max i.val j.val)*slotWidth A s+c

noncomputable def stride (i j : Fin A) (s : Shape) (c : ℕ) := 2^(trailBits i j s c)*s.suff

noncomputable def wordWidth (i j : Fin A) (s : Shape) (c : ℕ) := stride i j s c*(2*(s.w+1))

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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

theorem marks_size {w : ℕ} (x : List (Dusk.Grain w)) :
    size (x.map Dusk.mark) = x.length * (4*(w+1)+4)+1 := by
  induction x with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, size_cons, Dusk.volume, ih, List.length_cons, Nat.succ_mul]; omega

/-- Append the exact number of zero records specified by the padding header.
The second tally, for the later truncation, survives unchanged. -/
theorem appendZeros (w e : I → ℕ) (xs : (i : I) → List (Dusk.Grain (w i)))
    (nonempty : ∀ i, xs i ≠ []) :
    let N i := (xs i).length
    let V i := (N i + e i + 1)*(w i + 1)
    BoundedTask V V (fun i => send ((tally (e i),tally (N i)), (xs i).map Dusk.mark))
      (fun i => send (tally (N i), padded (e i) (xs i))) := by
  intro N V
  let z (i : I) := Dusk.mark (0 : Dusk.Grain (w i))
  let word (i : I) := (xs i).map Dusk.mark
  let p (i : I) := ((tally (e i),tally (N i)),word i)
  let q (i : I) := (List.replicate (e i) (z i),tally (N i),word i)
  have prep (i : I) : prepare (p i) = ((tally (e i),z i),(tally (N i),word i)) := by
    simp only [prepare,p,Prod.mk.injEq,true_and,and_true]
    cases E : xs i with
    | nil => exact (nonempty i E).elim
    | cons a l => simp only [word,E,List.map_cons,List.headD_cons,zeroLike_mark,z]
  have gen := (generate.on fun i => (tally (e i),z i)).left (fun i => send (tally (N i),word i))
  simp only [tally_length] at gen
  have setup := easy_prepare.on p
  simp only [prep] at setup
  have mid : Task (fun i => (e i+1)*size (z i)) (fun i => send ((tally (e i),z i),(tally (N i),word i)))
      (fun i => send (q i)) := gen
  have whole := (setup.compose mid).compose (easy_finish.on q)
  have result (i : I) : finish (q i) = (tally (N i), padded (e i) (xs i)) := rfl
  simp only [result] at whole
  apply (BoundedTask.of_time whole).bound 40 60 <;> intro i
  · simp only [p,q,word,z,size_prod,size_tally,tally_length,size_replicate,marks_size,V,N,
      Dusk.mark,Bits.size_word,Dusk.trip_length]
    ring_nf
    omega
  · change size (p i)+(size (p i)+(e i+1)*size (z i)+size (q i))+1 ≤ 60*(V i+1)
    simp only [p,q,word,z,size_prod,size_tally,tally_length,size_replicate,marks_size,V,N,
      Dusk.mark,Bits.size_word,Dusk.trip_length]
    ring_nf
    omega

/-- After the transforms, keep exactly the records of the original array.
The operation works on arbitrary output entries in the padded rows. -/
theorem truncate (w n : I → ℕ) (ys : (i : I) → List (Dusk.Grain (w i)))
    (fits : ∀ i, n i ≤ (ys i).length) :
    let V i := ((ys i).length+1)*(w i+1)
    BoundedTask V V (fun i => send (tally (n i),(ys i).map Dusk.mark))
      (fun i => send (((ys i).take (n i)).map Dusk.mark)) := by
  intro V
  have cut := ((easy_cut (Easy.identity (X := Tally × List Dusk.Pair))).compose Easy.fst).on
    (fun i => (tally (n i),(ys i).map Dusk.mark))
  simp only [cutLists,id_eq,tally_length,← List.map_take] at cut
  apply (BoundedTask.of_time cut).bound 12 24 <;> intro i
  · simp only [size_prod,size_tally,tally_length,marks_size,V]
    have := fits i; ring_nf; omega
  · change size (tally (n i),(ys i).map Dusk.mark)+size (tally (n i),(ys i).map Dusk.mark)+1 ≤ _
    simp only [size_prod,size_tally,tally_length,marks_size,V]
    have := fits i; ring_nf; omega

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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

theorem flat_size (A : ℕ) (s : Shape) (x : Data s) :
    size (flat A s x) = count A s * (4*(s.w+1)+4)+1 := by
  rw [flat, ← List.map_map, PhysicalWalsh.Padding.marks_size, List.length_map, List.length_range]

theorem base_count (A : ℕ) (s : Shape) (h : s.level=0) : count A s = s.pref*4*s.suff := by
  simp [count,inner,grow,h,Nat.mul_assoc]

noncomputable def keep (z : Header.Wire × List Dusk.Pair) := (z,z.1)
noncomputable def returnWire (z : (BaseWire × List Dusk.Pair) × Header.Wire) := (z.2,z.1.2)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeEntry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatching a compact Walsh request

The first tally in the compact descriptor is the remaining recursion level.
Testing whether it is empty supplies the branch taken by the recursive tape
interpreter while preserving the descriptor and every record in the input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Space

theorem dispatch_easy : Easy dispatch :=
  (((Easy.fst.compose Easy.fst).compose Easy.fst).compose (Carry.vacant Unit) |>.compose
    (show Easy (! · : Bool → Bool) from Easy.finite _)).pair Easy.identity

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address-ordered tape input and output of a recursive Walsh template

A nonterminal has complete batches of `W` spectator blocks. The split and
merge tape programs preserve the two layout rulers. Their returned records
are those at the parent ordinals given by `lane` and `unlane`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh PhysicalWalsh.ChildLanes Space

noncomputable def cell (A W : ℕ) (s : Shape) (x : Data s)
    (g : Fin (groups W s)) (j : Fin W) (b : Fin (inner A s)) : Dusk.Pair :=
  Dusk.mark (x ((g.val*W+j.val)*inner A s+b.val))

/-- The resident parent bank volume, used by both full-stream permutations. -/
noncomputable def nodeVolume (A : ℕ) (s : Shape) := (count A s+1)*(s.w+1)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRouteIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed column gate on a compact descriptor and one flat array

The permutation sees a single ordered list of complete records. The Walsh
caller retains its own header and restores the singleton bank on return.
When both column indices coincide the caller simply returns its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open IntegerMultiplication Code Space PhysicalWalsh

noncomputable abbrev Saved := PhysicalWalshGrid.Header × Header.Wire
noncomputable abbrev Stream := List Dusk.Pair

noncomputable def prep (z : Saved × List Stream) := ((z.1.2,z.2.headD []),z.1)
noncomputable def done_ (z : Stream × Saved) := (z.2,[z.1])

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshKernelAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem flat_get (a : ℕ) (cs : List (Column a)) (j : Fin (a+1)) (i : ℕ) (hi : i < cs.length) :
    (flatBits a cs)[j.val*cs.length+i]? = cs[i]?.map (fun c => KernelSelectorAlign.get a c j) := by
  induction a with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    simp [flatBits, bitStreams, KernelSelectorAlign.get]
  | succ a ih =>
    change ((cs.map Prod.fst) ++ flatBits a (cs.map Prod.snd))[_]? = _
    refine Fin.cases ?_ (fun r => ?_) j
    · simp [List.getElem?_append_left, hi, KernelSelectorAlign.get]
    · have hi' : i < (cs.map Prod.snd).length := by simpa using hi
      have hbound : (cs.map Prod.fst).length ≤ r.succ.val*cs.length+i := by
        simp only [List.length_map, Fin.val_succ, Nat.succ_mul]
        omega
      rw [List.getElem?_append_right hbound]
      have he : r.succ.val*cs.length+i-(cs.map Prod.fst).length = r.val*cs.length+i := by
        simp only [List.length_map, Fin.val_succ, Nat.succ_mul]
        omega
      rw [he]
      simpa [KernelSelectorAlign.get, Function.comp_def] using ih (cs.map Prod.snd) r hi'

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

theorem fullFlat {n : ℕ} (y x : Fin (2^n)) :
    BoxFin.flatWalsh Finset.univ y x =
      ∏ p : Fin n, bitFactor (y.val.testBit p.val) (x.val.testBit p.val) := by
  classical
  have hs : BoxFin.offBits Finset.univ y x := by intro p hp; simp at hp
  simp only [BoxFin.flatWalsh, Matrix.of_apply, ite_eq_left hs, bitFactor, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, Bool.and_eq_true]
  congr 1
  rw [← prod_filter]
  simp [BoxFin.physicalOverlap]

end
end FlatWalshKernel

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

noncomputable abbrev Source := Header.Wire × List Dusk.Pair
noncomputable def retain (z : Source) := (z,z.1)

structure Legal (K : Kit) (R : ℕ) : Prop where
  positive : 0 < R
  saveReg : Within R K.save
  swapReg : Within R K.swap
  eraseReg : Within R K.erase
  saves : Scans K.save retain
  swaps : Scans K.swap (Prod.swap : List Dusk.Pair × Header.Wire → Source)
  erases : Scans K.erase (Prod.snd : Source → List Dusk.Pair)

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effect of a physical elementary gate on an ordinal

A record's ordinal can be read as a prefix, a higher bit, an intervening
gap, a lower bit, and a suffix. Toggling either bit, conditionally on the
other, gives exactly the corresponding XOR on the binary address above the
possibly non-power-of-two spectator stride. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementaryIndex

open PhysicalWalsh.ElementaryGate (rank natAction Bits2)

/-- The finite gate lookup is precisely a one-bit XOR of the word quotient
for every natural ordinal, with arbitrary spectator stride. -/
theorem natAction_bits {A : ℕ} (src dst : Fin A) (ne : src ≠ dst) (s : Shape) (t n : ℕ) :
    natAction (ElementarySchedule.gap src dst s t) (ElementarySchedule.suff src dst s t) (rewire src dst) n =
      toggle (ElementarySchedule.offset src s t) (ElementarySchedule.offset dst s t) s.suff n := by
  let G := ElementarySchedule.gap src dst s t
  let B := ElementarySchedule.suff src dst s t
  let p := n/B/2/G/2
  let h := n/B/2/G%2
  let g := n/B/2%G
  let l := n/B%2
  let b := n%B
  have hh : h < 2 := Nat.mod_lt _ (by decide)
  have hg : g < G := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : l < 2 := Nat.mod_lt _ (by decide)
  have hb : b < B := Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos)
  have total : rank G B p h g l b = n := coordinates G B n
  let lo := ElementarySchedule.low src dst s t
  let hi := ElementarySchedule.high src dst s t
  have apart : lo < hi := ElementarySchedule.low_lt_high ne s t
  by_cases order : src.val < dst.val
  · have cmp : A-1-dst.val ≤ A-1-src.val := by omega
    have low : lo = ElementarySchedule.offset dst s t := by simp [lo,ElementarySchedule.low,ElementarySchedule.offset,min_eq_right cmp]
    have high : hi = ElementarySchedule.offset src s t := by simp [hi,ElementarySchedule.high,ElementarySchedule.offset,max_eq_left cmp]
    rw [← high,← low]
    have eq := low_target (p:=p) apart s.suff_pos hh hg hl hb
    change rank G B p h g (if h=1 then 1-l else l) b = toggle hi lo s.suff (rank G B p h g l b) at eq
    rw [total] at eq
    change rank G B p (rewire src dst (⟨h,hh⟩,⟨l,hl⟩)).1 g (rewire src dst (⟨h,hh⟩,⟨l,hl⟩)).2 b = _
    by_cases bit : h=1 <;> simpa [rewire,order,bit,flip] using eq
  · have cmp : A-1-src.val ≤ A-1-dst.val := by omega
    have low : lo = ElementarySchedule.offset src s t := by simp [lo,ElementarySchedule.low,ElementarySchedule.offset,min_eq_left cmp]
    have high : hi = ElementarySchedule.offset dst s t := by simp [hi,ElementarySchedule.high,ElementarySchedule.offset,max_eq_right cmp]
    rw [← low,← high]
    have eq := high_target (p:=p) apart s.suff_pos hh hg hl hb
    change rank G B p (if l=1 then 1-h else h) g l b = toggle lo hi s.suff (rank G B p h g l b) at eq
    rw [total] at eq
    change rank G B p (rewire src dst (⟨h,hh⟩,⟨l,hl⟩)).1 g (rewire src dst (⟨h,hh⟩,⟨l,hl⟩)).2 b = _
    by_cases bit : l=1 <;> simpa [rewire,order,bit,flip] using eq

end PhysicalWalshNode.ElementaryIndex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a whole-slot swap from its low and high fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorSwap

open IntegerMultiplication Code PhysicalWalshNode PhysicalWalshCompileXorRoute
open KernelPass.ComputableSyntax (Raw)
open CommonRegisters GeneratorSyntax

noncomputable abbrev Params := Raw × ℕ × ℕ

noncomputable def reverseKey (k : Params) : Params := (k.1,k.2.2,k.2.1)

/-- For decreasing axes the low field takes three directed XORs, followed by
one packed rectangle interchange for the high field. -/
noncomputable def ordered (K : Kit) (low high : Params → Cmd) (k : Params) : Cmd :=
  K.chain (K.chain (K.chain (low k) (low (reverseKey k))) (low k)) (high k)

/-- Canonicalize the axis order in the compiler, including a one-scan diagonal. -/
noncomputable def command (K : Kit) (low high : Params → Cmd) (k : Params) : Cmd :=
  if k.2.2 < k.2.1 then ordered K low high k
  else if k.2.1 < k.2.2 then ordered K low high (reverseKey k)
  else K.erase

end PhysicalWalshCompileXorSwap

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

structure World (σ : Bits2 → Bits2) where
  w : ℕ
  count : ℕ
  steps : ℕ
  P : Fin steps → ℕ
  G : Fin steps → ℕ
  B : Fin steps → ℕ
  pPos : ∀ j, 0 < P j
  gPos : ∀ j, 0 < G j
  bPos : ∀ j, 0 < B j
  dims : ∀ j, P j*2*G j*2*B j = count
  row : ℕ → ℕ → Dusk.Grain w
  next : ∀ (j : Fin steps) n, row (j.val+1) n = row j (natAction (G j) (B j) σ n)

variable {σ : Bits2 → Bits2}

noncomputable def volume (t : World σ) := (t.count+1)*(t.w+1)

end PhysicalWalshCompileLowWalk

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical prefix-XOR commands for varying Walsh templates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax Filter
open PhysicalWalshCompileSwapRulers (Control )
open ElementaryGate (Bits2)

noncomputable def emitter (header : Control → Cmd) (w : Bool → Cmd) (k : Control) :=
  (KernelEffectiveFamily.leftCmd (header k)).join (if k.2.2.1 < k.2.2.2.1 then w true else w false)

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw-template addressing of the named elementary XOR sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code PhysicalWalshNode
open KernelPass.ComputableSyntax KernelPass.ComputableSyntax.Packed CommonRegisters GeneratorSyntax

/-- The reserve degree, raw template, and directed pair select the five control literals. -/
noncomputable def rawKey (p : ℕ × PhysicalWalshCompileXorSwap.Params) : PhysicalWalshCompileSwapRulers.Control :=
  let raw := p.2.1
  (raw.1, ((KernelPass.ComputableSyntax.Shape.algebra raw.1).parse raw.2).1.1, p.2.2.1, p.2.2.2, p.1)

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileEntry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed entry command for the compiled recursive Walsh family

The recursion flag comes from the leading level ruler in the compact node
header. The same scan retains the complete input stream for every template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space Filter PhysicalWalshNode KernelPass
open GeneratorSyntax CommonRegisters PhysicalWalsh
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (dispatch)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (dispatch_easy)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (dispatch_wire)

/-- A single scan over the physical input tags the recursive invocation. -/
noncomputable def entry : Cmd := Classical.choose (exists_scanner dispatch_easy)

end PhysicalWalshCompile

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

noncomputable abbrev Fields := List Tally × PhysicalWalshGrid.Header × Header.Wire

noncomputable def rulers (a W : ℕ) (s : Shape) := List.replicate (groups W s) (tally (inner (a+1) s))

end PhysicalWalshCompile.FrameHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameCode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Saved := PhysicalWalshGrid.Header × Header.Wire

/-- Leave the grid and descriptor parked while the lane scanner reads its rulers. -/
noncomputable def arrange {X : Type} (p : FrameHeader.Fields × X) : (Cuts × X) × Saved := ((p.1.1,p.2),p.1.2)

end PhysicalWalshCompile.FrameCode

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

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open GeneratorSyntax CommonRegisters Filter

noncomputable def save (p : Bank × FrameCode.Saved) := (p.2,p.1)
noncomputable def strip (p : FrameCode.Saved × Bank) := (p.1.2,p.2)
noncomputable def finish (p : Flat × FrameCode.Saved) := (p.2.2,p.1)

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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

noncomputable def word {w : ℕ} (x : Dusk.Grain w) := encode (Dusk.mark x)

@[simp] theorem word_length {w : ℕ} (x : Dusk.Grain w) : (word x).length = 2*(w+1) := by
  simp [word,encode,Dusk.mark,Nat.two_mul]

@[simp] theorem decode_word {w : ℕ} (x : Dusk.Grain w) : decode (word x) = Dusk.mark x := by
  simp only [decode,Carry.half_v,ruler_length,word_length,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact Piecework.cut_of_length _ _ _ (by simp [Dusk.mark])

theorem words_size {w : ℕ} (xs : List (Dusk.Grain w)) :
    size (xs.map word) = xs.length*(4*(w+1)+2)+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,size_cons, Bits.size_word,word_length,ih,
      List.length_cons,Nat.succ_mul]; omega

variable {I : Type} (w : I → ℕ) (x : (i : I) → List (Dusk.Grain (w i)))

theorem decodeRows :
    let V i := ((x i).length+1)*(w i+1)
    BoundedTask V V (fun i => send ((x i).map word)) (fun i => send ((x i).map Dusk.mark)) := by
  intro V
  have run := decode_easy.mapping.on (fun i => (x i).map word)
  simp only [List.map_map, Function.comp_def, decode_word] at run
  apply (BoundedTask.of_time run).bound 12 24 <;> intro i
  · rw [words_size]; dsimp [V]; ring_nf; omega
  · change size ((x i).map word)+size ((x i).map word)+1 ≤ 24*(V i+1)
    rw [words_size]; dsimp [V]; ring_nf; omega

theorem reshapeBy_easy : Easy reshapeBy :=
  ((Easy.fst.pair (Easy.snd.compose Easy.flatten)).compose Piecework.easy).compose Easy.fst

theorem cutSizes (n b : ℕ) :
    size (List.replicate n (tally b)) = n*(2*b+2)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,size_cons,ih,size_tally,tally_length]
    ring

/-- A single streaming repartition of arbitrary incoming bitstrings. The
machine expands the two tallies to the exact cut list, then cuts the bit
transcript into equal-width rows. Neither row count nor row width is fixed
in the program. -/
theorem reshape (rows width : I → ℕ) (xs ys : I → List (List Bool))
    (same : ∀ i, (xs i).flatten = (ys i).flatten)
    (count : ∀ i, (ys i).length = rows i)
    (lengths : ∀ i y, y ∈ ys i → y.length = width i) :
    let V i := size (xs i)+(rows i+1)*(width i+1)
    BoundedTask V V (fun i => send ((tally (rows i),tally (width i)),xs i))
      (fun i => send (ys i)) := by
  intro V
  let cuts i := List.replicate (rows i) (tally (width i))
  let hdr i := (tally (rows i),tally (width i))
  have gen := (generate.on hdr).left (fun i => send (xs i))
  have split := reshapeBy_easy.on (fun i => (cuts i,xs i))
  have ok i : reshapeBy (cuts i,xs i) = ys i := by
    change (Piecework.segment (List.replicate _ _) (xs i).flatten).1 = _
    rw [same,← many (ys i) _ _ (count i) (lengths i), Piecework.prescribed]
  simp only [ok] at split
  have g : Task (fun i => (rows i+1)*size (tally (width i)))
      (fun i => send (hdr i,xs i)) (fun i => send (cuts i,xs i)) := by
    simpa only [hdr,cuts,tally_length,Nat.add_comm,send_prod,size] using gen
  have run := g.compose split
  apply (BoundedTask.of_time run).bound 12 20 <;> intro i
  · simp only [cuts,size_prod,cutSizes,size_tally,tally_length,V]; ring_nf; omega
  · change size (hdr i,xs i)+((rows i+1)*size (tally (width i))+size (cuts i,xs i))+1 ≤ _
    simp only [cuts,hdr,size_prod,cutSizes,size_tally,tally_length,V]; ring_nf; omega

/-- All the coefficient words for one fixed prefix form a single bitstring. -/
noncomputable def row {w : ℕ} (g : List (Dusk.Grain w)) := g.flatMap word

@[simp] theorem row_length {w : ℕ} (g : List (Dusk.Grain w)) :
    (row g).length = g.length*(2*(w+1)) := by
  induction g with
  | nil => simp [row]
  | cons x xs ih => simp only [row, List.flatMap_cons, List.length_append, word_length,
      List.length_cons, Nat.succ_mul] at *; omega

theorem flat_words {w : ℕ} (gs : List (List (Dusk.Grain w))) :
    (gs.flatten.map word).flatten = (gs.map row).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatten_cons,List.map_append,List.flatten_append,
      List.map_cons,ih,row,List.flatMap_def]

theorem bitrows_size (gs : List (List Bool)) (b : ℕ)
    (h : ∀ x ∈ gs, x.length = b) : size gs = gs.length*(2*b+2)+1 := by
  induction gs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    simp only [size_cons,Bits.size_word,hx,ih hs,List.length_cons,Nat.succ_mul]
    omega

variable (b : I → ℕ) (gs : (i : I) → List (List (Dusk.Grain (w i))))
    (uniform : ∀ i g, g ∈ gs i → g.length = b i)

include uniform

theorem row_width (i : I) (bits : List Bool) (h : bits ∈ (gs i).map row) :
    bits.length = b i*(2*(w i+1)) := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
  rw [row_length,uniform i g hg]

/-- Group contiguous coefficient records into the uniform bitstring payload
for one swap row. The input header contains exactly two tally rulers. -/
theorem pack :
    let n i := (gs i).length
    let V i := (n i+1)*(b i+1)*(w i+1)
    BoundedTask V V
      (fun i => send ((tally (n i),tally (b i*(2*(w i+1)))),(gs i).flatten.map Dusk.mark))
      (fun i => send ((gs i).map row)) := by
  intro n V
  let hdr i := (tally (n i),tally (b i*(2*(w i+1))))
  have map : Easy (fun p : (Tally × Tally) × List Dusk.Pair => (p.1,p.2.map encode)) :=
    Easy.fst.pair (Easy.snd.compose encode_easy.mapping)
  let raw i := (gs i).flatten
  have pre := map.on (fun i => (hdr i,(raw i).map Dusk.mark))
  simp only [List.map_map] at pre
  have run := reshape n (fun i => b i*(2*(w i+1))) (fun i => (raw i).map word)
    (fun i => (gs i).map row) (fun i => flat_words _) (fun i => List.length_map row)
    (row_width w b gs uniform)
  have step := (BoundedTask.of_time pre).compose run
  apply step.bound 32 48 <;> intro i
  all_goals
    simp only [send_count,size_prod,hdr,size_tally,tally_length,words_size,
      PhysicalWalsh.Padding.marks_size,raw,count_flat _ _ (uniform i),V,n]
  · ring_nf; omega
  · rw [← max_add_add_right]; apply max_le <;> ring_nf <;> omega

/-- Restore the original record boundaries after any permutation of entire
packed rows. The two tallies are the total record count and record bit width. -/
theorem unpack :
    let n i := (gs i).length
    let V i := (n i+1)*(b i+1)*(w i+1)
    BoundedTask V V
      (fun i => send ((tally (n i*b i),tally (2*(w i+1))),(gs i).map row))
      (fun i => send ((gs i).flatten.map Dusk.mark)) := by
  intro n V
  let raw i := (gs i).flatten
  have split := reshape (fun i => n i*b i) (fun i => 2*(w i+1))
    (fun i => (gs i).map row) (fun i => (raw i).map word) (fun i => (flat_words _).symm)
    (fun i => by simp only [List.length_map,raw,count_flat _ _ (uniform i),n])
    (fun _ _ h => by obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; exact word_length v)
  have decoded := decodeRows w raw
  apply (split.compose decoded).bound 20 24 <;> intro i
  all_goals
    simp only [bitrows_size _ _ (row_width w b gs uniform i),List.length_map,raw,count_flat _ _ (uniform i),V,n]
  · ring_nf; omega
  · rw [← max_add_add_right]; apply max_le <;> ring_nf <;> omega

omit uniform

/-- The suffix of an ordinal record remains in place inside its swap payload. -/
noncomputable def payload {w : ℕ} (b : ℕ) (x : ℕ → Dusk.Grain w) (n : ℕ) :=
  ((List.range b).map (fun j => word (x (n*b+j)))).flatten

theorem rows_blocks {w} (n b) (x : ℕ → Dusk.Grain w) :
    (blocks n b x).map row = (List.range n).map (payload b x) := by
  simp only [blocks,List.map_map,row,block,List.flatMap_def,Function.comp_def]
  rfl

@[simp] theorem payload_length {w} (b) (x : ℕ → Dusk.Grain w) (n) :
    (payload b x n).length = b*(2*(w+1)) := by
  have h := row_length (block b x n)
  simpa only [block,row,List.flatMap_def,List.map_map,payload,Function.comp_def,
    List.length_map,List.length_range] using h

noncomputable def payloadBeads {w : ℕ} (b : ℕ) (x : ℕ → Dusk.Grain w) (n : ℕ) :
    Fin (b*(2*(w+1))) → Bead :=
  bitstringBeads (payload b x n) (payload_length b x n)

variable (n : I → ℕ) (r : (i : I) → ℕ → Dusk.Grain (w i))

/-- Convert the flat physical stream into rows indexed by the high ordinal.
Each row contains all of its suffix records in their existing order. -/
theorem packOrdinal (hn : ∀ i, 0 < n i) (hb : ∀ i, 0 < b i) :
    let V i := (n i*b i+1)*(w i+1)
    BoundedTask V V
      (fun i => send ((tally (n i),tally (b i*(2*(w i+1)))),
        (List.range (n i*b i)).map (Dusk.mark ∘ r i)))
      (fun i => send ((List.range (n i)).map (payload (b i) (r i)))) := by
  intro V
  have run := pack w b (fun i => blocks (n i) (b i) (r i))
    (fun i => block_uniform (n i) (b i) (r i))
  have len i : (blocks (n i) (b i) (r i)).length = n i := by simp [blocks]
  simp only [len,flatten_blocks,rows_blocks,List.map_map] at run
  exact run.bound 4 4 (fun i => reduced_charge (hn i) (hb i))
    (fun i => reduced_charge (hn i) (hb i))

/-- Convert packed bitstring rows back to the flat physical Walsh stream. -/
theorem unpackOrdinal (hn : ∀ i, 0 < n i) (hb : ∀ i, 0 < b i) :
    let V i := (n i*b i+1)*(w i+1)
    BoundedTask V V
      (fun i => send ((tally (n i*b i),tally (2*(w i+1))),
        (List.range (n i)).map (payload (b i) (r i))))
      (fun i => send ((List.range (n i*b i)).map (Dusk.mark ∘ r i))) := by
  intro V
  have run := unpack w b (fun i => blocks (n i) (b i) (r i))
    (fun i => block_uniform (n i) (b i) (r i))
  have len i : (blocks (n i) (b i) (r i)).length = n i := by simp [blocks]
  simp only [len,flatten_blocks,rows_blocks,List.map_map] at run
  exact run.bound 4 4 (fun i => reduced_charge (hn i) (hb i))
    (fun i => reduced_charge (hn i) (hb i))

end PhysicalWalshSwapCodec

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Native position programs number their three chunks from least to most significant. -/
noncomputable def gate (n : ℕ) : Gate := (2,1,List.ofFn (fun j : Fin n => unaryPort (some j)))

noncomputable def program (n G : ℕ) := expand ((tally n,tally G),gate n)

/-- The complete unary read table is manufactured by a polynomial header
program from the group width. No input row is consulted. -/
theorem program_has {X : Type} {r : Regime X} {n G : X → ℕ} (hn : Realizes r n) (hG : Realizes r G) :
    r.Has (fun x => program (n x) (G x)) := by
  have ports := (hn.thenDo Iter.poly_line).ez ((Easy.some (X:=Tally)).mapping)
  have indices : r.Has (fun x => (gate (n x)).2.2) := by
    convert ports using 2 with x
    simp [gate,Iter.lineup,unaryPort,List.map_ofFn,Function.comp_def]
  exact ((hn.pair hG).pair ((Regime.fixed (2 : Fin 3)).pair ((Regime.fixed (1 : Fin 3)).pair indices))).thenDo expand_poly

end PhysicalWalsh.XorSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorForest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the annotated opcode forest from a single header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorForest

open IntegerMultiplication Code Strip Space

variable {X Q : Type} [Codec Q] {r : Regime X} {ops : X → List Q}

/-- Serializing the chronological opcode list after attaching its common header
produces precisely the descriptor forest read by the bounded schedule. -/
theorem encode (header : Tree) (qs : List Q) :
    send (polyPush id (header,qs)) = Task.forest (fun q => .fork header (send q)) qs := by
  rw [← Task.forest_send, polyPush, Task.forest_map]
  rfl

/-- Make one copy of the original physical header on each emitted opcode. -/
theorem small (z : Q) (h : r.Has ops) :
    r.Small (fun x => Task.forest (fun q => .fork (r.header x) (send q)) (ops x)) := by
  have header : r.Has r.header := r.self
  have paired := (header.pair h).thenDo (Poly.push (.atom false : Tree) z Poly.identity)
  change r.Small (fun x => send (polyPush id (r.header x,ops x))) at paired
  simpa only [encode] using paired

/-- One polynomial bounds the actual preparation time, workspace, whole
descriptor forest, and each individual descriptor in the schedule. -/
theorem bounded (z : Q) (h : r.Has ops) : ∃ D H : ℕ,
    let b x := H*(r.scale x+1)^D
    let key x (q : Q) := Tree.fork (r.header x) (send q)
    let forest x := Task.forest (key x) (ops x)
    BoundedTask b b r.header forest ∧ (∀ x, (forest x).count ≤ b x) ∧
      ∀ x q, q ∈ ops x → (key x q).count ≤ b x := by
  have prep := small z h
  have extent := prep.extent
  obtain ⟨time,dt,cmd⟩ := prep
  obtain ⟨D,H,bound⟩ := (r.gauge.add dt).add extent
  refine ⟨D,H,?_,?_,?_⟩
  · apply (BoundedTask.of_time cmd).mono <;> intro x <;> have := bound x <;> dsimp only at * <;> omega
  · intro x
    have := bound x
    dsimp only at *
    omega
  · intro x q hq
    have mem : (r.header x,q) ∈ polyPush id (r.header x, ops x) :=
      List.mem_map_of_mem (f := fun op => (r.header x,op)) hq
    have less := (size_bel mem).le
    rw [size, size, encode] at less
    exact less.trans (by have := bound x; dsimp only at *; omega)

open Controlled Controlled.PositionProgram Controlled.PositionPreparation

end PhysicalWalsh.XorForest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform physical program for an entire slot-to-slot XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve

noncomputable abbrev instructions (k : ℕ) := XorSweep.program (k/3) (guardWidth k)

end PhysicalWalsh.XorWindow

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

/-- Flat record ordinal of the high row, native Boolean address, and spectator. -/
noncomputable def wordAddress (L S pref : ℕ) (low : Fin S) (w : Fin (3*L) → Bool) : ℕ :=
  (pref*2^(3*L)+((BoxFin.addressDigits (3*L)).symm w).val)*S+low.val

open IntegerMultiplication.Adic IntegerMultiplication.Packed

end PhysicalWalsh.XorSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorHeaderRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emit the interior gate's header while its record stream is parked -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInteriorHeader

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax PhysicalWalshCompile
open KernelPass.ComputableSyntax

/-- Width is taken from precisely the raw plan consumed by the recursive compiler. -/
noncomputable def rawKey (e : ℕ × Raw) : Control :=
  (e.2.1, ((KernelPass.ComputableSyntax.Shape.algebra e.2.1).parse e.2.2).1.1,0,0,e.1)

end PhysicalWalshCompileInteriorHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reusing a compact descriptor when the interior pass changes row length -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior
open PhysicalWalshCompileXorRoute CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax

/-- Width and arity are both computed from the public finite template. -/
noncomputable def dimensions (r : Raw) := (r.1, ((KernelPass.ComputableSyntax.Shape.algebra r.1).parse r.2).1.1)

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two fixed programs for packing and unpacking arbitrary suffix widths -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapCodec
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshSwapCodec

structure Batch where
  w : ℕ
  b : ℕ
  n : ℕ
  bpos : 0 < b
  npos : 0 < n
  data : ℕ → Dusk.Grain w

namespace Batch

noncomputable def work (t : Batch) := (t.n*t.b+1)*(t.w+1)
noncomputable def stream (t : Batch) := (List.range (t.n*t.b)).map (Dusk.mark ∘ t.data)
noncomputable def packed (t : Batch) := (List.range t.n).map (payload t.b t.data)
noncomputable def packKey (t : Batch) := (tally t.n,tally (t.b*(2*(t.w+1))))
noncomputable def unpackKey (t : Batch) := (tally (t.n*t.b),tally (2*(t.w+1)))

end Batch

noncomputable def Packs (c : Cmd) := ClosedRuns c Batch.work Batch.work
  (fun t => send (t.packKey,t.stream)) (send ∘ Batch.packed)
noncomputable def Unpacks (c : Cmd) := ClosedRuns c Batch.work Batch.work
  (fun t => send (t.unpackKey,t.packed)) (send ∘ Batch.stream)

end PhysicalWalshCompileSwapCodec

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
open KernelEffectiveFamily (leftCmd)
open CommonRegisters GeneratorSyntax Filter

noncomputable def Frame.supply (F : Frame) (key body : Cmd) : Cmd :=
  (F.keep.join (leftCmd ((leftCmd key).join body))).join F.swap

end PhysicalWalshCompileSwapStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the fixed preprocessing and postprocessing passes of a slot swap -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap
open IntegerMultiplication Code Space PhysicalWalsh
open ElementarySchedule (slotWidth)

noncomputable def wideExtra (ρ : ℝ) (A : ℕ) (s : Shape) :=
  ⌈(((count A s+1)*(s.w+1) : ℕ):ℝ) * ((slotWidth A s+1 : ℕ):ℝ)^ρ⌉₊

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapPadded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The generated high-field interchange on a padded Walsh row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapPadded

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshNode.SlotSwap (Packet wideExtra)
open PhysicalWalshCompileSwapRulers (Control )
open CommonRegisters GeneratorSyntax Filter

/-- All three stages preserve the same compact descriptor. -/
noncomputable def build (frame : PhysicalWalshCompileSwapStage.Frame) (pk rc up : Control → Cmd)
    (pack unpack rect : Cmd) (k : Control) := (frame.supply (pk k) pack).join
      ((frame.supply (rc k) rect).join (frame.supply (up k) unpack))

end PhysicalWalshCompileSwapPadded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorSelect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective choice of the five physical passes for a directed column XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code KernelPass.ComputableSyntax CommonRegisters GeneratorSyntax

/-- A slot-interchange primitive is indexed by its enclosing template and two
axis numbers. The caller requests only pairs with a larger first index. -/
noncomputable abbrev SwapArgs := Raw × ℕ × ℕ

/-- Order a swap request for the physical primitive, with a separate
descriptor-erasing command for a repeated slot. -/
noncomputable def ordered (skip : Cmd) (swap : SwapArgs → Cmd) (e : SwapArgs) :=
  if e.2.1 = e.2.2 then skip
  else if e.2.2 < e.2.1 then swap e else swap (e.1,e.2.2,e.2.1)

/-- Conjugate a canonical gate by two swaps. Their reverse order restores
each record to the original slot coordinates. -/
noncomputable def emit (link : Cmd → Cmd → Cmd) (skip : Cmd) (swap : SwapArgs → Cmd) (front : Raw → Cmd)
    (target source : Raw → ℕ) (raw : Raw) (op : Op) : Cmd :=
  let dst := arg op 0
  let src := arg op 1
  if dst = src then skip else
    let first := ordered skip swap (raw,src,source raw)
    let next := ordered skip swap (raw,exchange src (source raw) dst,target raw)
    link (link (link (link first next) (front raw)) next) first

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorRouteParam
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Directed Walsh routing with an external arithmetic calibration -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute
open IntegerMultiplication Code KernelPass.ComputableSyntax PhysicalWalshNode PhysicalWalshContext
open GeneratorSyntax CommonRegisters

variable {Z : Type} [Primcodable Z]

noncomputable def emitWith (K : Kit) (swap : Z × SwapArgs → Cmd) (front : Z × Raw → Cmd)
    (e : Z × Raw) (op : Op) :=
  emit K.chain K.erase (fun k => swap (e.1,k)) (fun raw => front (e.1,raw))
    (canonicalTarget ∘ Prod.fst) (canonicalSource ∘ Prod.fst) e.2 op

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshParamHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padding and depth from runtime template parameters

The same command computes the logarithm and the binary padding count when
the radix and fanout vary as parts of the physical descriptor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ParamHeader

open IntegerMultiplication Code Carry Staff Strip

variable {I : Type} {r : Regime I} {a w k s n : I → ℕ}

theorem log_realizes (ha : Realizes r a) (hA : ∀ i, 1 < a i) (hn : Realizes r n) :
    Realizes r (fun i => Nat.log (a i) (n i)) := by
  let addOne := (floor_ n hn).plus (Realizes.fix 1)
  have pow := (Figure.of_spoken (landing n hn a ha)).repeated addOne
  have pred := (Figure.of_spoken (landing n hn n hn)).compare_ pow
  have record := (Realizes.fix 0).select (Realizes.fix 1) pred
  have test (i : I) (j : Fin (n i)) : (if n i < (a i)^(j.val+1) then 0 else 1) =
      (if j.val < Nat.log (a i) (n i) then 1 else 0) := by
    by_cases h : n i < (a i)^(j.val+1)
    · have t := Nat.log_lt_of_lt_pow' (by omega : j.val+1 ≠ 0) h
      simp [h, show ¬j.val < Nat.log (a i) (n i) by omega]
    · have t := Nat.le_log_of_pow_le (hA i) (le_of_not_gt h)
      simp [h, show j.val < Nat.log (a i) (n i) by omega]
  have rows : r.Has (fun i => List.ofFn
      (fun j : Fin (n i) => tally (if n i < (a i)^(j.val+1) then 0 else 1))) :=
    harvest n hn _ record
  simpa only [Function.comp_def,test,PaddingHeader.markedPrefix _ _ (Nat.log_le_self _ _),Realizes,box]
    using rows.ez Easy.flatten

theorem depth_realizes (ha : Realizes r a) (hA : ∀ i, 1 < a i) (hs : Realizes r s) :
    Realizes r (fun i => WalshPadding.depth (a i) (s i)) :=
  log_realizes ha hA (hs.dividing (Realizes.fix 2))

theorem paddedRows_figure (ha : Realizes r a) (hA : ∀ i, 1 < a i)
    (hw : Realizes r w) (hk : Realizes r k) (hs : Realizes r s) :
    Figure r (fun i => WalshPadding.paddedRows (2^(k i-s i)) (w i) (WalshPadding.depth (a i) (s i))) := by
  let q := PaddingHeader.rows_figure hk hs
  let m := (Figure.of_spoken hw).repeated (depth_realizes ha hA hs)
  have q' := m.multiplied (((q.added m).subtracted (Figure.natural 1)).quotients m)
  simpa only [WalshPadding.paddedRows, Nat.ceilDiv_eq_add_pred_div] using q'

theorem extra_figure (ha : Realizes r a) (hA : ∀ i, 1 < a i)
    (hw : Realizes r w) (hk : Realizes r k) (hs : Realizes r s) :
    Figure r (fun i => PaddingHeader.extra (a i) (w i) (k i) (s i)) :=
  ((paddedRows_figure ha hA hw hk hs).subtracted (PaddingHeader.rows_figure hk hs)).multiplied
    (PaddingHeader.rowSize_figure hs)

end PhysicalWalsh.ParamHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveHeaders
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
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

open IntegerMultiplication Code Carry Staff Strip PhysicalWalshNode CommonRegisters GeneratorSyntax

variable {I : Type} {r : Regime I} {a b k s w j t : I → ℕ}

theorem digitLen (ha : Realizes r a) (base : ∀ i, 1 < a i) (hs : Realizes r s) :
    Realizes r (fun i => (walshPieceDigits (a i) (s i)).length) := by
  have half := hs.dividing (Realizes.fix 2)
  have h := (Realizes.fix 0).select ((ParamHeader.depth_realizes ha base hs).plus (Realizes.fix 1))
    (half.below (Realizes.fix 1))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  by_cases zero : s i / 2 = 0
  · simp [walshPieceDigits, zero]
  · rw [walshPieceDigits,Nat.length_digits _ _ (base i) zero]
    simp [WalshPadding.depth,show ¬s i/2 < 1 by omega]

noncomputable def native (A W : ℕ) (hW : 0<W) (p : ℕ×ℕ×ℕ) :=
  (schedule A W hW p.1 p.2.1 p.2.2).map (Header.wire A)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSelector
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the interior XOR branch from the compact descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Staff Strip Carry Space PhysicalWalsh
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (recordWidth)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (pref)

noncomputable def unpack (x : (Bool × Header.Wire) × List Dusk.Pair) := (x.1.1,x.1.2,x.2)

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridMixNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

/-- Decode one selected finite row in its physical order. The same selector
may be used for the ordinal tape layout and for a prefix/suffix fibre. -/
noncomputable def decodeRow (p : ℕ) (u : U) (select : J → F) (x : (layout L w).Row u) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun t => Grid.meaning p (w u) (x (select t)))

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridScaleNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Headroom and error for a physical dyadic scaling pass

Every selected entry uses the dyadic coefficient at its physical address signature.
The operator gain depends only on the finite coefficient table. The local error
accounts for one fixed-point rounding per selected complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication PhysicalWalsh KernelPass

variable {a q : ℕ} {U F J : Type} [Fintype J]
variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

/-- Ideal scale on a row of physical addresses, including its spectator entries. -/
noncomputable def idealScaleRow (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (u : U) (select : J → F)
    (v : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  KernelScaleNorm.action table (KernelScaleBank.signature L test u ∘ select) v

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def activeRow (k suffix : ℕ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  let m := 2^k
  ∑ j : Fin (2^k), BoxFin.flatWalsh Finset.univ
      ⟨(n/suffix)%m, Nat.mod_lt _ (by positivity)⟩ j *
      x (((n/suffix/m)*m+j.val)*suffix+n%suffix)

noncomputable def idealRow (A : ℕ) (s : Shape) : (ℕ → ℂ) → ℕ → ℂ := activeRow (grow A s.level) s.suff

noncomputable def block (A : ℕ) (s : Shape) :
    Matrix ((Fin s.pref × Fin s.suff) × Address A s) ((Fin s.pref × Fin s.suff) × Address A s) ℂ :=
  (1 : Matrix (Fin s.pref × Fin s.suff) _ ℂ) ⊗ₖ BoxFin.flatWalsh Finset.univ

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRowFusion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fusion of adjacent Walsh fields in packed order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Finset FlatWalshKernel
noncomputable section

@[simp] theorem activeRow_zero (suffix : ℕ) (x : ℕ → ℂ) :
    activeRow 0 suffix x = x := by
  funext n
  unfold activeRow
  simp_rw [fullFlat]
  simp [Nat.div_add_mod']

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable section


/-- The exact pair transform, transported back to the packed order. -/
noncomputable def ideal (hk : 1 ≤ k) : EuclideanSpace ℂ (Fin (2^k)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2^k)) :=
  ((ProductRecovery.pull (pack hk).symm).toLinearIsometry.comp (directWalsh _)).comp
    (ProductRecovery.pull (pack hk)).toLinearIsometry

end
end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i)
  (x y : (i : I) → Fin (2^k i) → Record (k i))

noncomputable section

/-- The terminal exact operation acts isometrically at either parity. -/
noncomputable def finishIdeal (k s : ℕ) : EuclideanSpace ℂ (Fin (2^k)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2^k)) :=
  if h : 1 ≤ k ∧ s%2 = 1 then ideal h.1 else LinearIsometry.id

end
end PhysicalWalsh.Odd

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

structure TrimInput where
  w : ℕ
  n : ℕ
  ys : List (Dusk.Grain w)
  fits : n ≤ ys.length

structure GridInput where
  k : ℕ
  s : ℕ
  sel : s ≤ k
  row : ℕ → Record k

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def baseValues (p : ℕ) (s : Shape) (x : Data s) : EuclideanSpace ℂ (Fin (baseSize s)) :=
  WithLp.toLp 2 fun t => Grid.meaning p s.w (x t.val)

noncomputable def baseIsometry (s : Shape) : EuclideanSpace ℂ (Fin (baseSize s)) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Fin (baseSize s)) :=
  matrixIsometry _ (field_unitary s.pref s.suff)

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and visited cells for a recursive selected-bit Walsh piece

A raw compact descriptor and flat, marked record array enter the fixed piece
program. It computes the initial dispatch tag, executes the recursive kernel,
and returns the same compact descriptor with the transformed record array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

noncomputable def pieceTime (A W calls : ℕ) (ρ c : ℝ) (L P : ℕ → ℝ) (s : Shape) : ℕ :=
  charge W calls (localTime A ρ c (L s.w) (P s.w)) s.level (bitVolume A s)

noncomputable def pieceSpace (A W : ℕ) (c : ℝ) (P : ℕ → ℝ) (s : Shape) : ℕ :=
  charge W 1 (localSpace c (P s.w)) s.level (bitVolume A s)

end PhysicalWalshNode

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

structure Input extends Descriptor where
  w : ℕ
  xs : List (Dusk.Grain w)
  len : xs.length = 2^k
  sel : s ≤ k
  occ : extra A W k s ≤ 2^k

noncomputable def volume (v : Input) := num v.toDescriptor*(v.w+1)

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

noncomputable abbrev H := Header.Wire

end PhysicalWalshNode.SwapPrefixCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorCodecCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed physical packing and unpacking commands shared by every Walsh plan -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Space EffectiveBoundedTask PhysicalWalshSwapCodec

structure Packet where
  n : ℕ
  n_pos : 0 < n
  s : ℕ
  s_pos : 0 < s
  w : ℕ
  data : ℕ → Dusk.Grain w

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorForestCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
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

theorem boundedSchedule_run {X A : Type*} [Inhabited A] {D : X → Type*} {cmd : Cmd}
    (stages : X → List A) (key : X → A → Tree) (box : (x : X) → D x → Tree)
    (next : (x : X) → D x → A → D x) (charge : X → A → ℕ) (allowance volume : X → ℕ)
    (step : _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs cmd (fun i : (x : X) × {a // a ∈ stages x} × D x => charge i.1 i.2.1)
      (fun i => volume i.1)
      (fun i => .fork (key i.1 i.2.1) (box i.1 i.2.2))
      (fun i => box i.1 (next i.1 i.2.2 i.2.1)))
    (forestCap : ∀ x, (Task.forest (key x) (stages x)).count ≤ volume x)
    (dataCap : ∀ x d, (box x d).count ≤ volume x)
    (callCap : ∀ x, ∀ a ∈ stages x, charge x a + (key x a).count + 1 ≤ allowance x) :
    _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs (RegisterTagFold.command cmd) (fun i : (x:X) × D x => (stages i.1).length * allowance i.1 + 1)
      (fun i => volume i.1)
      (fun i => .fork (Task.forest (key i.1) (stages i.1)) (box i.1 i.2))
      (fun i => box i.1 ((stages i.1).foldl (next i.1) i.2)) := by
  let Y := (x : X) × D x
  let m (y : Y) := (stages y.1).length
  let atStage (y : Y) (j : ℕ) : A := ((stages y.1)[j]?).getD default
  let data (y : Y) j := ((stages y.1).take j).foldl (next y.1) y.2
  let visit (i : (y : Y) × Fin (m y)) : (x : X) × {a // a ∈ stages x} × D x :=
    ⟨i.1.1, ⟨(stages i.1.1)[i.2.val],List.getElem_mem i.2.isLt⟩, data i.1 i.2.val⟩
  have elem (y : Y) (i : Fin (m y)) : atStage y i.val = (stages y.1)[i.val] := by
    simp only [atStage,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  have same (y : Y) : (List.range (m y)).map (atStage y) = stages y.1 := by
    apply List.ext_getElem
    · simp [m]
    · intro j h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      exact elem y ⟨j,h₂⟩
  have forestEq (y : Y) :
      Task.forest (fun j => key y.1 (atStage y j)) (List.range (m y)) =
        Task.forest (key y.1) (stages y.1) := by
    rw [← Task.forest_map, same]
  have sweep := Runs.explicit_indexedPasses (cmd := cmd) m (fun y j => key y.1 (atStage y j))
    (fun y j => box y.1 (data y j)) (fun y j => charge y.1 (atStage y j)) (fun y _ => volume y.1)
    (fun y => volume y.1) (Runs.explicit_conform (Runs.explicit_on step visit)
      (t' := fun i : (y : Y) × Fin (m y) => charge i.1.1 (atStage i.1 i.2.val))
      (s' := fun i : (y : Y) × Fin (m y) => volume i.1.1)
      (u' := fun i : (y : Y) × Fin (m y) => .fork (key i.1.1 (atStage i.1 i.2.val)) (box i.1.1 (data i.1 i.2.val)))
      (v' := fun i : (y : Y) × Fin (m y) => box i.1.1 (data i.1 (i.2.val+1))) (fun i => by simp [visit,elem]) (fun _ => rfl)
      (fun i => by simp [visit,elem]) (fun i => by
        dsimp only [visit,data]
        rw [List.take_succ_eq_append_getElem i.2.isLt, List.foldl_append]
        rfl))
    (fun y => (forestEq y) ▸ forestCap y.1) (fun y j _ => dataCap _ _) (fun _ _ _ => le_rfl)
  have out := Runs.explicit_mono sweep (t' := fun y => m y * allowance y.1 + 1)
    (fun y => Nat.succ_le_succ (by
      calc
        _ ≤ ∑ j ∈ Finset.range (m y), allowance y.1 := by
          apply Finset.sum_le_sum
          intro j hj
          let i : Fin (m y) := ⟨j, Finset.mem_range.mp hj⟩
          have hm : atStage y i.val ∈ stages y.1 := (elem y i) ▸ List.getElem_mem i.isLt
          exact callCap _ _ hm
        _ = _ := by simp)) (fun _ => le_rfl)
  exact Runs.explicit_conform out (fun _ => rfl) (fun _ => rfl) (fun y => by simp [forestEq,data])
    (fun y => by simp [data,m])

end XorSweep

namespace XorForest

variable {X : Type} {r : Regime X}

/-- Annotate the schedule on the left, followed by the bounded table fold. -/
noncomputable def programCmd (prep stage : Cmd) : Cmd :=
  (KernelEffectiveFamily.leftCmd prep).join (RegisterTagFold.command stage)

end XorForest
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorFrameCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generated command for packing, permuting, and unpacking a Walsh row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code CommonRegisters KernelEffectiveFamily GeneratorSyntax Filter Space PhysicalWalshGrid

/-- The first two calls preserve the unread keys in the right child.
The last call consumes the unpacking key. -/
noncomputable def threeCmd (first middle last : Cmd) : Cmd :=
  ((((framePackCmd.join (leftCmd first)).join frameGateCmd).join
    (leftCmd middle)).join frameUnpackCmd).join last

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMixedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable (x : (i : I) → PhaseAddress k i → Record (k i))
    (c : (i : I) → PhaseAddress k i → Record (guardedK (k i)))

noncomputable def phaseOutput (i : I) (j : PhaseAddress k i) : Record (k i) :=
  multiplyCoefficient (fractionBits (guardedK (k i))) (x i j) (c i j)

end FixedPoint

end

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

variable (f : Ops A l) (g : Ops A v) (guards : Guards A l) (u : U)
    (rowSize : v.Row u → ℝ) (gap : l.Row u → v.Row u → ℝ)

/-- The available headroom covers intermediates generated by this particular
program. Both the output norm and the distance from the ideal output are tracked. -/
noncomputable def NumericalStep {i o} (p : Plan A i o) (K cap δ : ℝ) : Prop :=
  ∀ (x : Rows l u i) (y : Rows v u i) (B e : ℝ), 0 ≤ B → 0 ≤ e →
    K * (B + e + δ) ≤ cap → BankBall u rowSize gap x y B e →
    Ready f guards p u x ∧ BankBall u rowSize gap (f.applyPlan p u x)
      (g.applyPlan p u y) (K * B) (K * (e+δ))

end PhysicalWalsh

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

noncomputable def meaningRow (p : ℕ) {s : Shape} (x : Data s) : IdealRow := fun n => Grid.meaning p s.w (x n)

noncomputable def laneCount (a W : ℕ) (s : Shape) := groups W s * inner (a+1) s

noncomputable def idealLane (A W : ℕ) (s : Shape) (y : IdealRow) (b : Fin W) (n : ℕ) : ℂ :=
  y ((n / inner A s * W + b.val) * inner A s + n % inner A s)

noncomputable def idealUnlane {W : ℕ} (A : ℕ) (hW : 0 < W) (s : Shape) (y : Fin W → IdealRow) (n : ℕ) : ℂ :=
  y ⟨n / inner A s % W, Nat.mod_lt _ hW⟩ (n / inner A s / W * inner A s + n % inner A s)

noncomputable def laneSize (a W : ℕ) (s : Shape) (y : IdealRow) : ℝ := ‖atWidth (laneCount a W s) y‖

noncomputable def laneGap (a W p : ℕ) (s : Shape) (x : Data s) (y : IdealRow) : ℝ :=
  ‖atWidth (laneCount a W s) (meaningRow p x) - atWidth (laneCount a W s) y‖

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeChild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def childIdeal (a W : ℕ) (axis : Fin (a+1)) (s : Shape) : IdealRow → IdealRow :=
  idealRow (a+1) (descend (a+1) W axis s)

noncomputable def nodeValues (A frac : ℕ) (s : Shape) (x : Data s) := atWidth (count A s) (meaningRow frac x)

noncomputable def nodeTarget (A frac : ℕ) (s : Shape) (x : Data s) := atWidth (count A s) (idealRow A s (meaningRow frac x))

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairRealization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-tape implementation of the rational local phase tables

P192's binary integer programs evaluate rational expressions while retaining
a positive denominator. The scaled square root adds a binary integer division
and one call to the P192 integer square root before the final rescaling.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication IntegerMultiplication.Brief IntegerMultiplication.Strip
  IntegerMultiplication.Staff IntegerMultiplication.Carry

variable {J : Type} {r : Regime J}

/-- A rational function represented by P192's polynomial tape setup language. -/
noncomputable abbrev RatRealized (r : Regime J) (q : J → ℚ) : Prop := Blot r (fun j ↦ (q j : ℝ))

/-- Two separately encoded rational components. -/
noncomputable abbrev PairRealized (r : Regime J) (q : J → ℚ × ℚ) : Prop :=
  RatRealized r (fun j ↦ (q j).1) ∧ RatRealized r (fun j ↦ (q j).2)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def decoded {w : ℕ} (p : ℕ) (x : ℕ → Dusk.Grain w) : IdealRow := fun n => Grid.meaning p w (x n)

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceEstimate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The full physical interval occupied by the nonzero recursion pieces,
including any extra spectator rows for fanout alignment. -/
noncomputable abbrev evenTarget (s : ℕ) (y : IdealRow) := activeRow (2*(s/2)) (2^(s%2)) y

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedControlledWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering an internal radix butterfly controlled by the half bit

Each of the three Walsh rounds acts on the designated radix bit, simultaneously
in both halves. All the control is in the three diagonal tables. On the active
half these tables contain just ones and on the idle half they use fixed eighth
roots of unity selected by the value of the radix bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication IntegerMultiplication.Axon SynchronizedPair Matrix

noncomputable section

variable {k : ℕ}

/-- The common unconditioned Walsh stage on an internal radix bit in both halves. -/
noncomputable def bothHalvesWalsh (i : Fin k) : Matrix (Fin (2^k) ⊕ Fin (2^k)) (Fin (2^k) ⊕ Fin (2^k)) ℂ :=
  let B := radixGateMatrix k (.butterfly i)
  fromBlocks B 0 0 B

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Availability of the actual header fields. The opcode and coordinate can
be binary. The precision and bit position support unary precision loops. -/
structure SlotQuery.Available {J : Type} (s : Regime J) (q : J → SlotQuery) : Prop where
  axis : Realizes s (fun j ↦ (q j).axis)
  width : Realizes s (fun j ↦ (q j).width)
  bits : Realizes s (fun j ↦ (q j).bits)
  arg : Realizes s (fun j ↦ (q j).arg)
  tag : Figure s (fun j ↦ (q j).tag)
  rank : Figure s (fun j ↦ (q j).rank.val)
  half : s.Has (fun j ↦ (q j).half)
  adj : s.Has (fun j ↦ (q j).adj)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlacedSlot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Metadata read from one physical short transform instruction. The borrowing
address is filled by the inverse placement. -/
noncomputable def SlotQuery.fromInst (a k bits : ℕ) [NeZero a] (op : Inst) : SlotQuery where
  axis := a
  width := k
  bits := bits
  tag := op.1.length
  arg := op.2.1.length
  half := false
  adj := op.2.2
  rank := 0
  axis_pos := NeZero.pos a

/-- The actual opcode, unary bit-position operand and orientation are the
three fields of the generated short-axis instruction. -/
noncomputable def SlotQuery.ofInstruction (a bits : ℕ) (op : Inst) (ha : 0 < a) : SlotQuery :=
  letI : NeZero a := ⟨ha.ne'⟩
  SlotQuery.fromInst a (paddedLog a) bits op

end PhaseTable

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
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits ChunkLoop

noncomputable abbrev RawInput := Tally × Operands
noncomputable abbrev Working := Operands × Word

noncomputable def prepare (x : RawInput) : Option Descriptor × Working :=
  (Uniform.Dyadic.checked (x.1, ruler x.2.1),
    (x.2.1.reverse, x.2.2.reverse), fill false (ruler (x.2.1 ++ x.2.2)))

/-- The encoded `some descriptor` has the same tree as `(true,descriptor)`
when the length guard succeeds. -/
noncomputable def buildCursor (x : (Bool × Descriptor) × Working) : Operands × ChunkLoop.State :=
  (x.2.1, ChunkCursor.initial x.1.2, x.2.2)

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkPhases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed register programs for the fenced product controller

The cursor test, digit query, and returned digit product have explicit stack
layouts. The query or answer is staged on register one, leaving the working
record on register zero throughout the digit call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkPhases

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkTask ChunkLoop
open Schoolbook (raw)

noncomputable def tag (b : Bundle) := (ChunkCursor.exhausted b.2.1,b)
noncomputable def preparePair (b : Bundle) := (query b,b)
noncomputable def collectPair (p : Word × Bundle) : Bundle := (p.2.1, update (p.2.2,p.1))
noncomputable def unwrap (b : Bundle) := b.2.2.reverse

end ChunkPhases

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

noncomputable def inputTapes (blank : A) (w : List ℕ) (data : I → Tape A) : Index I → Tape (Letter A I)
  | .inl k => mapTape (source blank) (Generator.inputTapes w k)
  | .inr (.inl i) => dataCell (data i)
  | .inr (.inr _) => romWord blank [] 0

noncomputable def generatorIndex : K' ↪ Index I := Function.Embedding.inl
noncomputable def loaderIndex : Universal.Index I ↪ Index I := Function.Embedding.inr
noncomputable def decoderIndex : Bool ↪ Index I :=
  ⟨fun b => if b then .inr (.inr false) else .inl .main,
    by intro b c h; cases b <;> cases c <;> simp_all⟩

noncomputable section
open scoped Classical

noncomputable def generate (blank : A) (c : Code) : Rule (Letter A I) (GenControl c) (Index I) :=
  CommonTapes.rule generatorIndex (alphabetRule (source blank) token (Generator.rule c))

noncomputable def parse (blank : A) (enum : Tag A I ≃ Fin (M+1)) :
    Rule (Letter A I) (GeneratorROM.Control M) (Index I) :=
  CommonTapes.rule decoderIndex (GeneratorROM.rule enum token Sum.inr (.inl blank))

noncomputable def prepare (blank : A) (c : Code) (enum : Tag A I ≃ Fin (M+1)) :=
  TapeSequence.rule (generate blank c) (parse blank enum) (decoderEntry M)

noncomputable def execute [Finite A] [Finite I] (blank : A) : Rule (Letter A I) (Loader.Control ⊕ PC) (Index I) :=
  CommonTapes.rule loaderIndex (Loader.installAndRun blank)

noncomputable def rule [Finite A] [Finite I] (blank : A) (c : Code) (enum : Tag A I ≃ Fin (M+1)) :
    Rule (Letter A I) (Control c M) (Index I) :=
  TapeSequence.rule (prepare blank c enum) (execute blank) (.inl .copy)

noncomputable def initial (blank : A) (c : Code) (w : List ℕ) (data : I → Tape A) :
    Config (Letter A I) (Control c M) (Index I) :=
  ⟨.inl (.inl (Generator.initial c []).pc),inputTapes blank w data⟩

end
end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInputRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev Index (I : Type) := Unit ⊕ GeneratorPipeline.Index I

noncomputable def copyIndex : Bool ↪ Index I :=
  ⟨fun b => if b then .inr (.inl .main) else .inl (),by
    intro x y eq
    cases x <;> cases y <;> simp_all⟩

noncomputable def pipelineIndex : GeneratorPipeline.Index I ↪ Index I := Function.Embedding.inr

noncomputable def copyRule (blank : A) (mark : Letter A I) : Rule (Letter A I) Generator.Input.Control (Index I) :=
  CommonTapes.rule copyIndex (Generator.Input.rule mark
    (GeneratorPipeline.source blank (some .cons)) (GeneratorPipeline.source blank (some .bit1)))

noncomputable def pipelineRule [Finite A] [Finite I] (blank : A) (c : Code) (enum : Tag A I ≃ Fin (M+1)) :=
  CommonTapes.rule pipelineIndex (GeneratorPipeline.rule blank c enum)

noncomputable def rule [Finite A] [Finite I] (blank : A) (mark : Letter A I) (c : Code)
    (enum : Tag A I ≃ Fin (M+1)) : Rule (Letter A I) (Control c M) (Index I) :=
  TapeSequence.rule (copyRule blank mark) (pipelineRule blank c enum)
    (.inl (.inl (Generator.initial c []).pc))

noncomputable def unaryTapes (blank : A) (mark : Letter A I) (H : ℤ) (j : ℕ) (d : I → Tape A) :
    Index I → Tape (Letter A I) :=
  Sum.elim (fun _ => Generator.Input.source (.inl blank) mark H j) (GeneratorPipeline.inputTapes blank [] d)

noncomputable def initial (blank : A) (mark : Letter A I) (c : Code) (H : ℤ) (j : ℕ) (d : I → Tape A) :
    Config (Letter A I) (Control c M) (Index I) :=
  ⟨.inl .copy,unaryTapes blank mark H j d⟩

/-- The pipeline's final control and every one of its tapes are preserved. -/
noncomputable def finalCfg (blank : A) (mark : Letter A I) (H : ℤ) (j : ℕ) {c : Code}
    (z : Config (Letter A I) (GeneratorPipeline.Control c M) (GeneratorPipeline.Index I)) :
    Config (Letter A I) (Control c M) (Index I) :=
  ⟨.inr z.pc,Sum.elim (fun _ => Generator.Input.source (.inl blank) mark H j) z.tape⟩

end
end GeneratorInputRun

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

/-- Absolute contents are described by `input` and `work`. `p` is the
input head coordinate, and all scratch heads are at `p` or `-p`. -/
noncomputable def layout {A I : Type} (input : ℤ → A) (work : ℤ → Cell A) (right : Bool)
    (p : ℤ) (q : Control) : Config (Cell A) Control (Option I) :=
  ⟨q, fun t => match t with
    | none => tapeAt (fun j => plain (input j)) p
    | some _ => tapeAt work (signed right p)⟩

variable {A I : Type} [DecidableEq A] (sep blank : A)
  (input : ℤ → A) (work : ℤ → Cell A)

noncomputable def marked (work : ℤ → Cell A) (right : Bool) (n : ℕ) : ℤ → Cell A :=
  Function.update work (signed right n) (setEnd right (work (signed right n)))

/-- A delimiter-separated input on its own tape, with the same initial
condition on each scratch tape. -/
noncomputable def withInput (blank : A) (s : List A) (scratch : Tape (Cell A)) (q : Control) :
    Config (Cell A) Control (Option I) :=
  ⟨q, fun t => match t with
    | none => Tape.loaded (plain blank) (s.map plain)
    | some _ => scratch⟩

end Uniform.FenceInit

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

variable {A Q I : Type} [Fintype I] [DecidableEq I]

noncomputable abbrev outputRule (src : I) (decode : A → Option Bool) (bit : Bool → Symbol A) :=
  Copy.rule (Sum.inl src : I ⊕ Bool) Reset.Cell.leftEnd Reset.Cell.origin
    (fun v => Copy.readWork decode v.val) bit

noncomputable abbrev rule (m : Rule A Q I) (rawBlank : A) (src : I)
    (decode : A → Option Bool) (bit : Bool → Symbol A) :=
  Release.rule (Attempt.rule rawBlank m) finished (outputRule src decode bit)

end Uniform.PublishedAttempt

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

noncomputable def snapshotCell (v : PublishedAttempt.Payload A) (p : ℤ) : PublishedAttempt.Symbol A :=
  ⟨v,v,decide (p=0),decide (p=0),decide (p=0)⟩

noncomputable def code (blank mark : A) (lit : PublishedAttempt.Symbol A) (l r : ℤ)
    (j : Bool × Bool) (p : ℤ) (v : Option Bool) : PublishedAttempt.Symbol A :=
  if j.2 then snapshotCell (if j.1 then .inr v else
    .inl (if v.isSome then mark else blank,Fence.bits l r p)) p else lit

noncomputable def overwrite (blank mark : A) (isClock : Bool) (v : Option Bool)
    (old : PublishedAttempt.Payload A) : PublishedAttempt.Payload A :=
  if isClock then .inr v else old.elim (fun t => .inl (if v.isSome then mark else blank,t.2)) Sum.inr

noncomputable def write (blank mark : A) (j : Bool × Bool) (v : Option Bool) (c : PublishedAttempt.Symbol A) :
    PublishedAttempt.Symbol A :=
  if j.2 then {c with val := overwrite blank mark j.1 v c.val, fixed := overwrite blank mark j.1 v c.fixed}
  else c

noncomputable def published (start : Q) (input : I → Tape A) (idx : I) (blank mark : A)
    (lit : PublishedAttempt.Symbol A) (lo hi : I → ℤ) (i a : ℕ) :=
  Release.active lit (Restart.start
    (Attempt.entry lo hi (raw start input idx blank mark i) (clock a)))

noncomputable def work (start : Q) (input : I → Tape A) (idx : I) (blank mark : A)
    (lit : PublishedAttempt.Symbol A) (lo hi : I → ℤ) (i a : ℕ) :=
  (SlotTracks.dataCfg (tags idx i a) (published start input idx blank mark lit lo hi i a)).tape

noncomputable def frame (start : Q) (input : I → Tape A) (idx : I) (blank mark : A)
    (lit : PublishedAttempt.Symbol A) (lo hi : I → ℤ) (i a u v : ℕ) :=
  ScheduleMachine.counters (none,lit) (some true,lit) i a (work start input idx blank mark lit lo hi u v)

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotBackground
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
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

@[simp] theorem perm_background (rawBlank : A) (lit : PublishedAttempt.Symbol A)
    (j : SlotLayout.Axis I) :
    perm rawBlank lit j (background rawBlank lit j) = (none, lit) := by
  classical
  obtain b | (_ | j) := j
  · rfl
  · rfl
  · exact Equiv.swap_apply_left _ _

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotBootstrap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing an initial scheduler frame from a fenced-tape computation

The raw computation synchronously writes a working symbol and its rollback
snapshot. Once it halts, one stationary step places cursor and frontier marks
under the heads. When the raw computation returns its heads to zero, all these
marks lie at the absolute origin.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBoot

open IntegerMultiplication TM SlotLayout
variable {A G I : Type}

/-- The two copies of a payload and its three frontier marks. -/
noncomputable def cell (o : Bool) (v : PublishedAttempt.Payload A) : Letter A :=
  (none, ⟨v, v, o, o, o⟩)

noncomputable def park (v : Fence.Symbol A) : Letter A := cell false (.inl v)

noncomputable def readWork (rawBlank : A) (v : Letter A) : Fence.Symbol A :=
  v.2.val.elim id (fun _ => (rawBlank, false, false))

noncomputable def staged (lit : PublishedAttempt.Symbol A) (raw : I → Tape (Fence.Symbol A)) :
    Axis I → Tape (Letter A)
  | .inr (some (.inl k)) => ⟨(raw k).pos, fun p => park ((raw k).view p)⟩
  | .inr (some (.inr _)) => ⟨0, fun _ => cell false (.inr none)⟩
  | .inl _ | .inr none => ⟨0, fun _ => (none, lit)⟩

noncomputable def ready (lit : PublishedAttempt.Symbol A) (raw : I → Tape (Fence.Symbol A)) :
    Axis I → Tape (Letter A)
  | .inr (some (.inl k)) => ⟨(raw k).pos, fun p => cell (decide (p=0)) (.inl ((raw k).view p))⟩
  | .inr (some (.inr _)) => ⟨0, fun p => cell (decide (p=0)) (.inr none)⟩
  | .inl _ => ⟨0, fun p => (if p=0 then some true else none, lit)⟩
  | .inr none => ⟨0, fun _ => (none, lit)⟩

noncomputable def writeWork (r : Axis I → Letter A) (op : I → Fence.Symbol A × Move)
    (j : Axis I) : Letter A × Move :=
  match j with
  | .inr (some (.inl k)) => (park (op k).1, (op k).2)
  | _ => (r j, .stay)

noncomputable def install (j : Axis I) (v : Letter A) : Letter A :=
  match j with
  | .inl _ => (some true, v.2)
  | .inr none => v
  | .inr (some _) => (v.1, {v.2 with origin := true, leftEnd := true, rightEnd := true})

noncomputable def rule (rawBlank : A) (m : Rule (Fence.Symbol A) G I) : Rule (Letter A) (Option G) (Axis I)
  | none, _ => none
  | some q, r =>
    match m q (fun k => readWork rawBlank (r (.inr (some (.inl k))))) with
    | some (q', op) => some (some q', writeWork r op)
    | none => some (none, fun j => (install j (r j), .stay))

variable (rawBlank : A) (m : Rule (Fence.Symbol A) G I) (lit : PublishedAttempt.Symbol A)

@[simp] theorem halt (tapes : Axis I → Tape (Letter A)) :
    advance (rule rawBlank m) ⟨none, tapes⟩ = none := rfl

end Uniform.SlotBoot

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

noncomputable def prepare (idx : I) (blank mark : A) : Rule (Letter A) Prep (Axis I) :=
  CommonTapes.rule (port idx) (SlotTracks.rule (write blank mark) RoundExpose.bothRule)

noncomputable def removeOne (idx : I) (blank mark : A) (b : Bool) :
    Rule (Letter A) SlotErase.State (Axis I) :=
  CommonTapes.rule (one idx b) (SlotErase.rule (write blank mark (b,true) none) Reset.Cell.origin)

noncomputable def remove (idx : I) (blank mark : A) : Rule (Letter A) Prep (Axis I) :=
  TapeSequence.rule (removeOne idx blank mark false) (removeOne idx blank mark true) .scan

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def executor (m : Rule A Q I) (start : Q) (idx src : I) (blank mark : A)
    (decode : A → Option Bool) (bit : Bool → PublishedAttempt.Symbol A) : Rule (Letter A) (PC Q I) (Axis I) :=
  SlotDispatch.rule (prepare idx blank mark)
    (SlotLift.trial (PublishedAttempt.rule m blank src decode bit)) (remove idx blank mark)
    (trialStart start) (.inl .scan) PublishedAttempt.accepted

end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def literal (a : A) : PublishedAttempt.Symbol A :=
  Rollback.duplicate (.inl (a,false,false))

noncomputable def symbol (a : A) : SlotLayout.Letter A := (none,literal a)

namespace Source
variable (s : Source A Q I) [Fintype I] [DecidableEq I]

/-- The finite table physically executes its own generation as part of each run. -/
noncomputable def driver (lo hi : ℕ → I → ℤ)
    (setup : Rule (SlotLayout.Letter A) G (SlotLayout.Axis I)) (first : G) :
    MultiplierDriver (SlotLayout.Letter A) G (IndexedSlot.PC Q I) (SlotLayout.Bank I)
      (Config (Fence.Symbol A) (Bool × Q) I) (Config (Fence.Symbol A) (Bool × Q) I) where
  bit := fun b => symbol (s.bit b)
  sep := symbol s.sep
  blank := symbol s.blank
  mark := (some true,literal s.blank)
  inp := some (.inl s.inp)
  out := none
  setup := setup
  beginSetup := first
  executor := SlotBlank.rule (SlotBlank.perm s.blank (literal s.blank))
    (executor s.m s.start s.idx s.out s.blank s.unary s.decode (fun b => literal (s.bit b)))
  beginTrial := entry
  accept := accepted
  work := fun n x j => SlotBlank.tape (SlotBlank.perm s.blank (literal s.blank) (.inr j))
    (SlotLayout.work s.start (s.input n x) s.idx s.blank s.unary (literal s.blank) (lo n) (hi n) 0 0 j)
  tick := tapeTick (Fence.guard s.m) (fun q => !q.1)
  candidate := fun n x i => Fence.marked (lo n) (hi n) false (s.candidate n x i)

end Source
end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInitial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal input and the common-blank physical scheduler frame -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout Timed
open _root_.OAI.Computability.NearSquareRoot.Uniform.Timed (mapTape)
variable {A Q G I : Type} [DecidableEq I]
variable (s : Source A Q I)

noncomputable def unmarked (t : Tape A) : Tape (Fence.Symbol A) := ⟨t.pos,fun p => (t.view p,false,false)⟩

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed input and the scaled physical multiplication driver

A fixed positive multiplier sets the reach of the common fence on every
candidate tape. The prelude_ installs it from the packed input before the
geometric scheduler begins.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout

variable {A Q I : Type}

variable (s : Source A Q I) [Fintype I] [DecidableEq I] [DecidableEq A]

noncomputable def physicalDriver_scaled (D : ℕ) :=
  s.driver (scaledLower D) (scaledUpper D)
    (SlotBlank.rule (SlotBlank.perm s.blank (literal s.blank))
      (SlotBoot.rule s.blank (SlotScaledInstall.rule D s.inp s.idx s.blank))) (some (SlotScaledInstall.start D))

open _root_.OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.Source (packed)

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorIndexed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal raw multiplication inputs for the generated candidate interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2
open Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

noncomputable def dataIndex (i : I) : Index I := .inr (.inr (.inl i))

noncomputable def indexedSource [Finite A] [Finite I] (c : Code) (enum : Tag A I ≃ Fin (M+1))
    (inp out : I) (blank sep : A) (bit : Bool → A) (decode : A → Option Bool) :
    Source (Letter A I) (Control c M) (Index I) where
  m := rule blank (.inr .origin) c enum
  start := .inl .copy
  inp := dataIndex inp
  idx := .inl ()
  out := dataIndex out
  blank := .inl blank
  sep := .inl sep
  bit := fun b => .inl (bit b)
  unary := .inr .origin
  decode := Sum.elim decode (fun _ => none)

/-- The public candidate sees its packed input on the designated tape with all
other data tapes initially empty. -/
noncomputable def packed (inp : I) (blank sep : A) (bit : Bool → A) (x y : List Bool) : I → Tape A :=
  (initialConfig () inp bit sep blank x y).tape

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCandidate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

/-- A candidate may have its own finite control. All candidates have the same tape
indices, physical symbols and read-vector order. -/
structure Programs (A I : Type) where
  Q : ℕ → Type
  count : ℕ → ℕ
  stateNumber : ∀ i, Q i ≃ Fin (count i)
  entry : ∀ i, Q i
  machine : ∀ i, Rule A (Q i) I
  reads : List (I → A)
  complete : ∀ r, r ∈ reads

noncomputable def Programs.code (f : Programs A I) (i : ℕ) :=
  Reindex.encode (f.stateNumber i) (f.entry i) (f.machine i) f.reads

noncomputable def Ports.bank (p : Ports A I) (n : ℕ) (x : Input n) :=
  packed p.inp p.blank p.sep p.bit (xbits x) (ybits x)

noncomputable def Programs.start (f : Programs A I) (p : Ports A I) (i n : ℕ) (x : Input n) :
    Config A (f.Q i) I := ⟨f.entry i,p.bank n x⟩

noncomputable def Ports.source [Finite A] [Finite I] (p : Ports A I) (c : Code) (enum : Tag A I ≃ Fin (M+1)) :=
  indexedSource c enum p.inp p.out p.blank p.sep p.bit p.decode

/-- For each candidate the generator contributes only a fixed additive number of
visited cells. Its finite code may add a fixed multiplicative factor to time. -/
structure Adapts [Fintype I] [DecidableEq I] {R : Type} (f : Programs A I) (p : Ports A I)
    (s : Source (Letter A I) R (Index I)) (i E : ℕ) : Prop where
  execute : ∀ n (x : Input n) {t S y}, Trace (advance (f.machine i)) (f.start p i n x) t y →
    advance (f.machine i) y = none → VisitsAtMost (f.machine i) (f.start p i n x) t S →
    ∃ u z, u+1 ≤ E*(t+1) ∧ Trace (advance s.m) (s.candidate n x i) u z ∧
      advance s.m z = none ∧ z.tape s.out = dataCell (y.tape p.out) ∧
      VisitsAtMost s.m (s.candidate n x i) u (S+E)
  forever : ∀ n (x : Input n), RunsForever (f.machine i) (f.start p i n x) →
    RunsForever s.m (s.candidate n x i)

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorRace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single literal multitape multiplier from effective staged candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal ScheduleMachine Filter Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

/-- This only charges the particular successful comparison. Other candidates may time
out at arbitrary widths or run forever. -/
noncomputable def Programs.Completes (f : Programs A I) (p : Ports A I) (i n : ℕ) (x : Input n)
    (t S : ℕ) : Prop :=
  ∃ y, Trace (advance (f.machine i)) (f.start p i n x) t y ∧ advance (f.machine i) y = none ∧
    VisitsAtMost (f.machine i) (f.start p i n x) t S

/-- Soundness quantifies over all halting programs. Each target exponent may choose
any one index, which can encode a template, arbitrary majorants and a digit split. -/
structure Programs.Comparisons (f : Programs A I) (p : Ports A I) (D K b : ℕ) : Prop where
  sound : ∀ i n (x : Input n) {t y}, Trace (advance (f.machine i)) (f.start p i n x) t y →
    advance (f.machine i) y = none → ∃ z, Source.Valid n x z ∧ whole p.blank (z.map p.bit) (y.tape p.out)
  fallback : ∀ n (x : Input n), ∃ t, f.Completes p 0 n x t (D*(n+1)) ∧ t+1 ≤ K*(n+1)^b
  fast : ∀ j : ℕ, ∃ i : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop, ∀ x : Input n,
    ∃ t, f.Completes p i n x t (D*(n+1)) ∧
      ((t+1 : ℕ) : ℝ) ≤ H*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPublish
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable (m : Rule A Q I) (src : I) (decode : A → Option Bool) (bit : Bool → A) (blank : A)

noncomputable def copying (old : I → Tape A) (k : ℕ) (w : List Bool) : Config A (Option Q) (Option I) :=
  ⟨none, deck (Function.update old src
    (Reset.atHead ((old src).pos + k) (old src).absolute))
    (Reset.atHead k (Uniform.Copy.written blank bit w k))⟩

end StagingPublish

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def copyingMoves [DecidableEq I] (src : I) (bit : Bool → A) (b : Bool)
    (read : Option I → A) : Option I → A × Move
  | none => (bit b,.right)
  | some j => (read (some j),if j = src then .right else .stay)

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxCompleteEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective families of physical stack machines with an output copy -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompleteRows

open IntegerMultiplication CommonAlphabet CNumbering

variable {X : Type*} [Primcodable X]

noncomputable def finish (b n k q r : ℕ) (old : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  if q = 0 then
    if digit b r (k+1) = 0 then none else some (0, pack (b*3) (n+1) (copyCmd b k r))
  else old.elim (some (0,pack (b*3) (n+1) (keep b r)))
    (fun z => some (z.1+1,pack (b*3) (n+1) (oldCmd b r z.2)))

end Generator.CompleteRows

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

noncomputable def checked (M : Marks B) (R : ℕ) (c : Config B Reset.Phase Unit) :=
  if -(R : ℤ) ≤ (c.tape ()).pos ∧ (c.tape ()).pos ≤ R then advance (headRule M) c else none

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

noncomputable def frame {A : Type} (rd : X → A) (wr : A → X) (h : ∀ a, rd (wr a) = a)
    (R : ℕ) (offset : I → ℤ) : StagingBank.Frame (markTrack rd wr) I where
  offset := offset
  enc _ z a := StagingReset.symbol R z (wr a)
  read_enc _ _ a := h a
  write_enc _ _ _ _ := rfl

noncomputable def imageTape {A : Type} (wr : A → X) (offset : ℤ) (t : Tape A) : Tape X :=
  ⟨offset+t.pos,wr ∘ t.view⟩

noncomputable def ports (e : Encoding X) (o : ℤ) (t : Index I → Tape Public.Letter) :
    Index I → Tape X := fun i => imageTape e.embed (headOffset o i) (t i)

noncomputable def active (e : Encoding X) (t : Index I → Tape Public.Letter) : Option I → Tape X
  | none => imageTape e.embed 0 (t (.inl false))
  | some i => imageTape e.embed 0 (t (.inr i))

end StagingPorts

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open ChunkTask ChunkLoop Bits

/-- A candidate is measured on its own private tapes, with literal public
input and a head-aligned full product on its public output. -/
noncomputable def Computes {I Q : Type} (m : Rule Public.Letter Q (Index I)) (start : Q)
    (product : Operands → Word) (time space : ℕ → ℕ) : Prop :=
  ∀ a : EqualWords, ∃ t ≤ time a.val.1.length, ∃ z,
    Trace (advance m) ⟨start,publicLoad a.val.1 a.val.2⟩ t z ∧ advance m z = none ∧
    z.tape (.inl true) = Tape.loaded none ((product a.val).map Public.bit) ∧
    VisitsAtMost m ⟨start,publicLoad a.val.1 a.val.2⟩ t (space a.val.1.length)

end StagingCall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigitRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource bounds for a literal multiplication digit call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open CommonAlphabet

/-- Extend the certified product to the operand type expected by the chunk
scheduler. Only positive equal-width inputs can enter a digit call. -/
noncomputable def digitProduct (z : MultiplicationInput → List Bool) (v : ChunkLoop.Operands) : Word :=
  if h : v.1.length = v.2.length ∧ 0 < v.1.length then z ⟨⟨v,h.1⟩,h.2⟩ else []

end GeneratorSyntax.Pack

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

noncomputable def columnEquiv (a : ℕ) : Column a ≃ Fin (2^(a+1)) :=
  let slots : Column a ≃ (Fin (a+1) → Bool) :=
    ⟨get a, ofFn a, KernelSelectorAlign.ofFn_get a, KernelSelectorAlign.get_ofFn a⟩
  slots.trans ((Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv)

/-- The little-endian binary numeral of the physical column. -/
noncomputable def columnRank (a : ℕ) (c : Column a) : ℕ := (columnEquiv a c).val

theorem columnRank_lt (a : ℕ) (c : Column a) : columnRank a c < 2^(a+1) :=
  (columnEquiv a c).isLt

noncomputable def columnUnrank (a : ℕ) (k : Fin (2^(a+1))) : Column a := (columnEquiv a).symm k

@[simp] theorem columnRank_unrank (a : ℕ) (k : Fin (2^(a+1))) :
    columnRank a (columnUnrank a k) = k.val :=
  congrArg Fin.val ((columnEquiv a).apply_symm_apply k)

@[simp] theorem columnUnrank_rank (a : ℕ) (c : Column a) :
    columnUnrank a ⟨columnRank a c, columnRank_lt a c⟩ = c :=
  (columnEquiv a).symm_apply_apply c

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

namespace KernelScaleStream
open _root_.OAI.Computability.NearSquareRoot.KernelScaleStream (tick)
noncomputable abbrev tagStep := @tick
end KernelScaleStream

namespace RegisterTagCoded
open IntegerMultiplication Code KernelComputableAddress
open KernelSelectorAlign (Column)

noncomputable abbrev state (p : P) := Option (Column p.1) × (Fin p.2.1 → ZMod 2)

noncomputable def step (p : P) (s : state p) (x : Column p.1) : state p :=
  KernelScaleStream.tagStep (KernelComputableSelector.test (p.1+1) p.2.1 p.2.2) s x

noncomputable def seed (p : P) : state p := (none,0)
noncomputable def result (p : P) (s : state p) := (packSig p.2.1 s.2).val

noncomputable def phase (p : P) (s : state p) := s.1.elim 0 (fun u => columnRank p.1 u + 1)
noncomputable def stateRank (p : P) (s : state p) := result p s + phase p s * modulus p
noncomputable def stateTree (p : P) (s : state p) := send (tally (stateRank p s))

/-- Rows enumerate the little-endian column ordinal and the numeric automaton state. -/
noncomputable def keys (p : P) : List (Column p.1 × ℕ) :=
  (List.finRange (2^(p.1+1))).flatMap fun k =>
    (List.range (stateCount p)).map (fun n => (columnUnrank p.1 k,n))

noncomputable def keyTree (p : P) (v : Column p.1 × ℕ) := (send v.1).fork (send (tally v.2))
noncomputable def nextTree (p : P) (v : Column p.1 × ℕ) := send (tally (tickRank p (columnRank p.1 v.1) v.2))

noncomputable def table (p : P) := (keys p).map fun v => (keyTree p v,nextTree p v)

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedSpell
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Spelling of a unary register, including its final empty-list marker. -/
noncomputable def tallyWord (n : ℕ) : List ℕ := (send (tally n)).spell.map ltr

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting literal parity-register transition and finalization tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded
open IntegerMultiplication Code KernelComputableAddress
open GeneratorSyntax (ltr Effective)

variable {X : Type*} [Primcodable X]

noncomputable def entryWords (p : P) (c n : ℕ) : RegisterTable.Word × RegisterTable.Word :=
  (2 :: (columnWord p.1 c ++ tallyWord n),tallyWord (tickRank p c n))

noncomputable def words (p : P) : RegisterTable.Table :=
  (List.range (2^(p.1+1))).flatMap fun c => (List.range (stateCount p)).map (entryWords p c)

noncomputable def finalWords (p : P) : RegisterTable.Table :=
  (List.range (stateCount p)).map (fun n => (tallyWord n,tallyWord (n % modulus p)))

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the generated parity-table command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagProgram
open IntegerMultiplication Code GeneratorSyntax EffectiveTask Filter RegisterTagCoded

noncomputable abbrev value (p : P) :=
  KernelScaleStream.tag (KernelComputableSelector.test (p.1+1) p.2.1 p.2.2)

noncomputable abbrev TableFamily (R : ℕ) := Family (P := P) R
  (fun p f => ((p.1+1)*f+1)*2^((p.1+1)*f)) (fun p f => send (tally ((p.1+1)*f)))
  (fun p f => send ((KernelSelector.addressColumns p.1 f).map (value p)))

end RegisterTagProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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


open IntegerMultiplication.Bits ChunkTask ChunkLoop
open ChunkPhases (input record digitQuery digitReply output Runs Bundle)

open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (inList_cost)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Ybase)

noncomputable def request (w : Operands) := w.1.map Ltr.bit ++ .sep :: w.2.map Ltr.bit

/-- Park the live record on register zero and the raw call data on register one. -/
noncomputable def slot (b : Bundle) (s : List Ltr) : Reg Ltr := Function.update (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (send b).spell) 1 s

structure Calls (load test prepare collect emit : Cmd) (C : ℕ) (m : Operands → Word)
    (p : Input) (result : List Ltr := output m p) : Prop where
  load_run : Runs load (C*(p.n+1)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (input p)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p 0))
  test_run : ∀ t ≤ p.count, Runs test (C*(p.n+1)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p t))
    (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.bit (decide (t=p.count)) :: record m p t))
  prepare_run : ∀ t < p.count, Runs prepare (C*(p.n+1)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p t))
    (slot (p.bundle m t) (request (digitQuery m p t)))
  collect_run : ∀ t < p.count, (digitReply m p t).length = 2*p.u →
    Runs collect (C*(p.n+1)) (slot (p.bundle m t) ((digitReply m p t).map Ltr.bit))
      (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p (t+1)))
  emit_run : Runs emit (C*(p.n+1)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p p.count)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw result)

end StagingPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOffer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def queryTape (e : Encoding X) (u : ℕ) (x y : List Bool) : Tape X :=
  StagingCopy.atPos (e.embed none) (-(2*u+1 : ℤ))
    ((StagingCopy.word x y).map fun a => e.embed (some a))

noncomputable def replyTape (e : Encoding X) (u : ℕ) : Tape X := StagingCopy.atPos (e.embed none) (-(2*u : ℤ)) []

noncomputable def blankBank (e : Encoding X) : Option I → Tape X := fun _ => Tape.loaded (e.embed none) []

noncomputable def bankData (e : Encoding X) (input : Tape X) : Option I → Tape X
  | none => input
  | some _ => Tape.loaded (e.embed none) []

noncomputable def privateBankInput (e : Encoding X) (x y : List Bool) : Option I → Tape X :=
  bankData e (Tape.loaded (e.embed none) ((rawWord x y).map e.embed))

noncomputable def localFrame (R : ℕ) : StagingBank.Frame (markTrack (X:=X) id id) Bool :=
  frame id id (fun _ => rfl) R (fun _ => 0)

end StagingOffer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def HasWidth (m : Operands → Word) := ∀ a : EqualWords, (m a.val).length = 2*a.val.1.length
noncomputable def Multiplies (m : Operands → Word) := ∀ a : EqualWords, bitValue (m a.val) = bitValue a.val.1 * bitValue a.val.2

end StagingProduct

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSource
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Converting a source digit rule only at the short-multiplication boundary -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSource

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline Bits
open ChunkLoop ChunkTask

variable {A Q I : Type} [DecidableEq I] [Fintype I]

/-- Conventional raw input, an exact whole output, and resource bounds of
the finite source machine before changing its alphabet. -/
noncomputable def Computes (m : Rule A Q I) (q : Q) (blank sep : A) (bit : Bool → A) (inp out : I)
    (f : Operands → Word) (T S : ℕ → ℕ) : Prop :=
  ∀ a : EqualWords,
    let init := loadedConfig q blank (sourceLoad bit sep inp a.val.1 a.val.2)
    ∃ t ≤ T a.val.1.length, ∃ z, Trace (advance m) init t z ∧ advance m z = none ∧
      whole blank ((f a.val).map bit) (z.tape out) ∧ VisitsAtMost m init t (S a.val.1.length)

end StagingSource

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem orient_tags {w : List Inst} {P : ℕ → Prop}
    (hw : ∀ y ∈ w, P y.1.length) (b : Bool) (y : Inst)
    (hy : y ∈ (if b then adj w else w)) : P y.1.length := by
  cases b with
  | false => exact hw y hy
  | true =>
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hw z (List.mem_reverse.mp hz)

theorem threeRounds_tags {P : ℕ → Prop} {t p : ℕ}
    (ht : P t) (hp : P p) (h1 : P (p + 1)) (h2 : P (p + 2)) (arg : Tally) :
    ∀ y ∈ threeRounds t p arg, P y.1.length := by
  simpa [threeRounds, inst, tally] using
    (show P t ∧ P p ∧ P t ∧ P (p + 1) ∧ P t ∧ P (p + 2) from ⟨ht, hp, ht, h1, ht, h2⟩)

theorem lowerInst_tag {x y : Inst} (hx : x.1.length ≤ 9) (hy : y ∈ lowerInst x) :
    LoweredTag y.1.length := by
  by_cases h2 : x.1.length = 2
  · simp only [lowerInst, h2, ite_true, if_true] at hy
    exact orient_tags (threeRounds_tags (P := LoweredTag) (t := 14) (p := 15)
      (by decide) (by decide) (by decide) (by decide) _) _ _ hy
  by_cases h3 : x.1.length = 3
  · simp only [lowerInst, h3, ite_true, if_true] at hy
    exact orient_tags (threeRounds_tags (P := LoweredTag) (t := 10) (p := 11)
      (by decide) (by decide) (by decide) (by decide) _) _ _ hy
  have hxy : y = x := by simpa [lowerInst, h2, h3] using hy
  subst y
  simp only [LoweredTag, phaseTags, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem loweredRestored_tag (k : Tally) {x : Inst} (hx : x ∈ loweredRestored k) :
    LoweredTag x.1.length := by
  obtain ⟨y, hy, hyx⟩ := List.mem_flatMap.mp hx
  exact lowerInst_tag (restored_fieldsBounded k y hy).1 hyx

theorem fixedInst_tag {k : Tally} {x y : Inst} (hx : LoweredTag x.1.length)
    (hy : y ∈ fixedInst k x) : FixedTag y.1.length := by
  by_cases ht : x.1.length = 14
  · by_cases ha : x.2.1.length < k.length
    · simp only [fixedInst, ht, ha, ite_true, if_true] at hy
      apply orient_tags (w := [inst 18 x.2.1, inst 10, inst 18 x.2.1]) _ _ _ hy
      simp [inst, tally, FixedTag]
    · simp [fixedInst, ht, ha] at hy
  · have hxy : y = x := by simpa [fixedInst, ht] using hy
    subst y
    rcases hx with hp | h | h | h
    · exact Or.inl hp
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact (ht h).elim

theorem fixedWord_tag (k : Tally) {x : Inst} (hx : x ∈ fixedWord k) :
    FixedTag x.1.length := by
  obtain ⟨y, hy, hyx⟩ := List.mem_flatMap.mp hx
  exact fixedInst_tag (loweredRestored_tag k hy) hyx

theorem fixedWord_tag_ne_fourteen (k : Tally) {x : Inst} (hx : x ∈ fixedWord k) :
    x.1.length ≠ 14 := by
  have h := fixedWord_tag k hx
  rintro he
  rw [he] at h
  exact (by decide : ¬ FixedTag 14) h

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedInternalRouting
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing a radix stage to the fixed physical half-selector bit -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication Net.Walsh Matrix SynchronizedPair

variable {k : ℕ}

theorem bothHalves_entry (i : Fin k) (x y : Fin (2 ^ k) ⊕ Fin (2 ^ k)) :
    bothHalvesWalsh i x y =
      (if (dilationAddress x).1 = (dilationAddress y).1 then
        radixGateMatrix k (.butterfly i) (dilationAddress x).2 (dilationAddress y).2 else 0) := by
  cases x <;> cases y <;> simp [bothHalvesWalsh, dilationAddress]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.routingCode_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem layerStage (kind : X → Kind) (bits : ∀ i, A i ≃ Fin 2 × S i)
    (eval : ∀ i, X → Matrix (A i) (A i) ℂ) (l : Layer (fun _ : Fin n => X) (fun _ => kind))
    (h : ∀ i x, l.action i = some x → ∃ s : Slot (A i), s.kind = kind x ∧ s.matrix (bits i) = eval i x) :
    GlobalStage bits (rowMatrix eval (serialize kind l)) := by
  classical
  have step (i : Fin n) : ∃ o : Option (Slot (A i)),
      (∀ s, o = some s → s.kind = l.slot) ∧
      (o.map (Slot.matrix (bits i))).getD 1 = ((l.action i).map (eval i)).getD 1 := by
    cases he : l.action i with
    | none => exact ⟨none, by simp⟩
    | some x =>
      obtain ⟨s, hs, hmat⟩ := h i x he
      exact ⟨some s, by simpa using hs.trans (l.compatible i x he), by simpa using hmat⟩
  choose op hk hm using step
  let layer : Layer (fun i => Slot (A i)) (fun _ s => s.kind) := ⟨l.slot, op, hk⟩
  have heq : rowMatrix eval (serialize kind l) =
      tensorMatrix (applyLayer (fun _ s => s.kind) (fun i => Slot.matrix (bits i)) layer) := by
    unfold rowMatrix
    apply congrArg tensorMatrix
    funext i
    rw [readBlock_serialize]
    exact (hm i).symm
  rw [heq]
  exact GlobalStage.of_layer bits layer

/-- Every generated row is a legal global stage. Only opcodes that occur in
the supplied local words need to have the indicated local matrix and kind. -/
theorem plan_globalStage (kind : X → Kind) (bits : ∀ i, A i ≃ Fin 2 × S i)
    (eval : ∀ i, X → Matrix (A i) (A i) ℂ) (w : Fin n → List X) (D : ℕ)
    (h : ∀ i x, x ∈ w i → ∃ s : Slot (A i), s.kind = kind x ∧ s.matrix (bits i) = eval i x)
    (r : Row X) (hr : r ∈ plan kind (List.ofFn w,tally D)) :
    GlobalStage bits (rowMatrix eval r) := by
  rw [plan_eq_schedule] at hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
  apply layerStage kind bits eval l
  intro i x hx
  apply h i x
  have hm : x ∈ (schedule (fun _ => kind) D w).filterMap (fun t => t.action i) :=
    List.mem_filterMap.mpr ⟨l, hl, hx⟩
  rw [schedule_filterMap] at hm
  exact List.mem_of_mem_take hm

/-- Exact product, legal stages, and depth all hold for one and the same
encoded descriptor stream. -/
theorem plan_correct [∀ i, Fintype (A i)] (kind : X → Kind) (bits : ∀ i, A i ≃ Fin 2 × S i)
    (eval : ∀ i, X → Matrix (A i) (A i) ℂ) (w : Fin n → List X) {D : ℕ}
    (hd : ∀ i, (w i).length ≤ D)
    (h : ∀ i x, x ∈ w i → ∃ s : Slot (A i), s.kind = kind x ∧ s.matrix (bits i) = eval i x) :
    let rows := plan kind (List.ofFn w,tally D)
    (rows.map (rowMatrix eval)).prod = tensorMatrix (fun i => ((w i).map (eval i)).prod) ∧
      (∀ r ∈ rows, GlobalStage bits (rowMatrix eval r)) ∧ rows.length = 3 * D := by
  exact ⟨plan_tensor kind eval w hd, plan_globalStage kind bits eval w D h,
    by simp [plan_eq_schedule]⟩

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchSlotProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The executable slot stream on a padded block

The setup writes the fixed-bit lowering of every batch in every axis pass.
The product of these literal slots acts by the tensor of the padded Fourier
transforms. Their serialized tags agree with their physical slot kinds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code AxisWord SynchronizedPadding ResidueFourier

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)

theorem typed_fixed {g : Fin m × Fin 15 × Inst} (hg : g ∈ typed k) :
    g.2.2 ∈ fixedWord (tally (k g.1)) := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  exact hx

theorem slot_product {A : Type} [Monoid A] (eval : SlotDescriptor → A)
    (gate : Fin m × Fin 15 × Inst → A)
    (h : ∀ g, ((lower (encode g)).map eval).prod = gate g) (l : List (Fin m × Fin 15 × Inst)) :
    ((localSlots (l.map encode)).map eval).prod = (l.map gate).prod := by
  induction l with
  | nil => simp [localSlots]
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons]
    change (((lower (encode g) ++ localSlots (l.map encode)).map eval).prod) = gate g * (l.map gate).prod
    rw [List.map_append, List.prod_append, h, ih]

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedChronologicalBox
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical forward and adjoint Fourier instructions in execution order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code Matrix SynchronizedBlocks
open SynchronizedLayers.ScheduleProgram

variable {k L : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]

/-- The chronological word: a column vector encounters its first listed
gate first. -/
noncomputable def executionPlan (p : Bool × Tally) := (directedPlan p).reverse

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common accounting function for the emitted fixed-candidate stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open IntegerMultiplication FixedCandidate FixedLayer SynchronizedLayers Filter
open DigitPacking IntegerMultiplication.Code EffectiveBoundedTask

noncomputable def commonClock {L P : Type*} (stages : List L) (s t : L → P → ℕ → ℕ) (p : P) (n : ℕ) :=
  commonArena stages s p n+phaseClock n+sumAt stages t p n

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSelectedMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing all physical Walsh mask bits of an indexed row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication Code Strip Staff SynchronizedLayers.ScheduleProgram SynchronizedBlocks
open BoxFin

noncomputable abbrev MaskInput := (Bool × Tally) × Tally
noncomputable abbrev MaskHeader := List (Tally × Tally) × Row SlotDescriptor

/-- Add the widths of all earlier axes and the high-bit index in this block's first axis. -/
noncomputable def bitAddress (p : List (Tally × Tally) × Tally) : Tally :=
  let i := 4*p.2.length
  ((p.1.take i).map Prod.fst).flatten ++ (Iter.pick ([],[]) (p.1,tally i)).1.tail

noncomputable def bitEntry (p : MaskHeader × Tally) : List Tally :=
  if (readBlock p.1.2 p.2.length).isSome then [bitAddress (p.1.1,p.2)] else []

/-- The set is produced as a list of positions in increasing block order. -/
noncomputable def livePositions (p : MaskHeader) : List Tally :=
  (Iter.lineup (tally (p.1.length/4))).flatMap (fun j => bitEntry (p,j))

/-- A mask in physical bit order, with one Boolean per bit of the packed array address. -/
noncomputable def emittedMask (p : MaskInput) : List Bool :=
  let row := (directedPlan p.1)[p.2.length]?.getD (false,(false,false),[])
  let used := livePositions (BoxProgram.encoded p.1.2,row.2)
  (Iter.lineup p.1.2).map (fun q => decide (q ∈ used))

noncomputable def maskRegime (X : Type) [Codec X] : Regime X := ⟨size,send,Dom.base _⟩

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end


