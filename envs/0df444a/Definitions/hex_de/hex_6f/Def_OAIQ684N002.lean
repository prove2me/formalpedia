-- Prove2me | Definitions.hex_de.hex_6f.Def_OAIQ684N002
-- name    : OAIQ684N002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:19:57.78491+00:00
-- url     : https://prove2.me/theorems/de6f086d-005f-58b7-bd63-03c862e4b79e
-- title:
--   Definitions bundle OAIQ684N002 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1157 declarations of OpenAI's Lean: 590 definitions, 35 inductive types or structures, 23 instances and 509 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Interface.outList`, `OAI.Computability.NearSquareRoot.BoxFin.lowBits`, `OAI.Computability.NearSquareRoot.BoxFin.offBits`, `OAI.Computability.NearSquareRoot.BoxFin.offset`, `OAI.Computability.NearSquareRoot.BoxFin.physicalOverlap`, `OAI.Computability.NearSquareRoot.BoxFin.widenRank`, `OAI.Computability.NearSquareRoot.BoxOrder.shape`, `OAI.Computability.NearSquareRoot.CRT.Address`, `OAI.Computability.NearSquareRoot.CRT.Agrees`, `OAI.Computability.NearSquareRoot.CRT.BlockPerm`, `OAI.Computability.NearSquareRoot.CRT.BlockPerm.parallel`, `OAI.Computability.NearSquareRoot.CRT.PreservesTags`, `OAI.Computability.NearSquareRoot.CRT.identityBlock`, `OAI.Computability.NearSquareRoot.CRT.shear`, `OAI.Computability.NearSquareRoot.CRT.translate`, `OAI.Computability.NearSquareRoot.CRTTable.AxisPadding`, `OAI.Computability.NearSquareRoot.CRTTable.AxisValue`, `OAI.Computability.NearSquareRoot.CRTTable.ExternalAxis`, `OAI.Computability.NearSquareRoot.CRTTable.ExternalValues`, `OAI.Computability.NearSquareRoot.CRTTable.LevelNode`, `OAI.Computability.NearSquareRoot.CRTTable.Native.Chosen`, `OAI.Computability.NearSquareRoot.CRTTable.Native.Port`, `OAI.Computability.NearSquareRoot.CRTTable.Native.controlSlots`, `OAI.Computability.NearSquareRoot.CRTTable.Native.externalSlots`, `OAI.Computability.NearSquareRoot.CRTTable.Native.localSlots`, `OAI.Computability.NearSquareRoot.CRTTable.NodeQuery`, `OAI.Computability.NearSquareRoot.CRTTable.Stage`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.ActsOn`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.atDepth`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.atLevel`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.bottomUp`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.indexedRows`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.labels`, `OAI.Computability.NearSquareRoot.CRTTable.Stage.layers`, `OAI.Computability.NearSquareRoot.CRTTable.TargetIndex`, `OAI.Computability.NearSquareRoot.CRTTable.addInside`, `OAI.Computability.NearSquareRoot.CRTTable.addressField`, `OAI.Computability.NearSquareRoot.CRTTable.axisNumber`, `OAI.Computability.NearSquareRoot.CRTTable.axisWidth`, `OAI.Computability.NearSquareRoot.CRTTable.coordinate` and 585 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeBitLetter`, `FiniteFourier_PrimeBitRectangles`, `FiniteFourier_PrimeCommonChartAgreement`, `FiniteFourier_PrimeCommonCoordinates`, `FiniteFourier_PrimeCommonKernel`, `FiniteFourier_PrimeCommonQuery`, `FiniteFourier_PrimeCommonSplit`, `FiniteFourier_PrimeCyclotomicExtension`, `FiniteFourier_PrimeEndpointAuxiliary`, `FiniteFourier_PrimeEndpointGeometry`, `FiniteFourier_PrimeRectangleDiagonal`, `FiniteFourier_PrimeRectangleGeometry`, `FiniteFourier_PrimeRectanglePairing`, `FiniteFourier_PrimeRectangleTransfer`, `FiniteFourier_PrimeRoutingGram`, `IntegerMultiplication_Interface`, `NearSquareRoot_Asymptotic`, `NearSquareRoot_BoundedBranch`, `NearSquareRoot_BoundedIndexedSweep`, `NearSquareRoot_BoundedProduct`, `NearSquareRoot_BoundedProductRight`, `NearSquareRoot_BoundedProgram`, `NearSquareRoot_BoundedProgramForget`, `NearSquareRoot_BoxDensity`, `NearSquareRoot_BoxOrder`, `NearSquareRoot_CRTControlledBatches`, `NearSquareRoot_CRTControlledCross`, `NearSquareRoot_CRTControlledFlatGate`, `NearSquareRoot_CRTControlledRepair`, `NearSquareRoot_CRTControlledReserve`, `NearSquareRoot_CRTControlledReserveFactor`, `NearSquareRoot_CRTControlledReserveMiddle`, `NearSquareRoot_CRTControlledReservePack`, `NearSquareRoot_CRTControlledReserveShort`, `NearSquareRoot_CRTControlledReserveSmall`, `NearSquareRoot_CRTControlledReserveTile`, `NearSquareRoot_CRTControlledResidues`, `NearSquareRoot_CRTControlledSizes`, `NearSquareRoot_CRTControlledThree`, `NearSquareRoot_CRTControlledTrimmed`, `NearSquareRoot_CRTPositionBorrowRows`, `NearSquareRoot_CRTPositionChunkSwap`, `NearSquareRoot_CRTPositionChunkView`, `NearSquareRoot_CRTPositionDescriptorEval`, `NearSquareRoot_CRTPositionEffectiveSweep`, `NearSquareRoot_CRTPositionFixedSchedule`, `NearSquareRoot_CRTPositionFourCommandWidths`, `NearSquareRoot_CRTPositionGuardRuler`, `NearSquareRoot_CRTPositionLayerTable`, `NearSquareRoot_CRTPositionMirror`, `NearSquareRoot_CRTPositionNamedSwap`, `NearSquareRoot_CRTPositionProgram`, `NearSquareRoot_CRTPositionProgramGather`, `NearSquareRoot_CRTPositionProgramLift`, `NearSquareRoot_CRTPositionProgramStream`, `NearSquareRoot_CRTPositionProgramTable`, `NearSquareRoot_CRTPositionProgramTableRate`, `NearSquareRoot_CRTPositionProgramTableRawRate`, `NearSquareRoot_CRTPositionShort`, `NearSquareRoot_CRTPositionTailFold`, `NearSquareRoot_CRTPositionTailTable`, `NearSquareRoot_CRTRouting`, `NearSquareRoot_CRTTableAxes`, `NearSquareRoot_CRTTableAxisList`, `NearSquareRoot_CRTTableBoxRun`, `NearSquareRoot_CRTTableCoefficients`, `NearSquareRoot_CRTTableControlPacking`, `NearSquareRoot_CRTTableEntry`, `NearSquareRoot_CRTTableInterval`, `NearSquareRoot_CRTTableLayerIndex`, `NearSquareRoot_CRTTableLayerProduct`, `NearSquareRoot_CRTTableLevelEntry`, `NearSquareRoot_CRTTableMerge`, `NearSquareRoot_CRTTableNativePlanGeometry`, `NearSquareRoot_CRTTableNode`, `NearSquareRoot_CRTTableNumericPorts`, `NearSquareRoot_CRTTablePackedAddress`, `NearSquareRoot_CRTTablePackedLayer`, `NearSquareRoot_CRTTablePackedSchedule`, `NearSquareRoot_CRTTablePrefix`, `NearSquareRoot_CRTTablePrefixProgram`, `NearSquareRoot_CRTTableSchedule`, `NearSquareRoot_CRTTableStage`, `NearSquareRoot_CRTTableStageSlots`, `NearSquareRoot_CRTTableTags`, `NearSquareRoot_CRTTableWordPorts`, `NearSquareRoot_CRTTree`, `NearSquareRoot_CommonAlphabet`, `NearSquareRoot_CommonAlphabetAlign`, `NearSquareRoot_CommonAlphabetAlignRewind`, `NearSquareRoot_CommonAlphabetAlignRun`, `NearSquareRoot_CommonAlphabetAlignSpace`, `NearSquareRoot_CommonAlphabetCode`, `NearSquareRoot_CommonAlphabetExpand`, `NearSquareRoot_CommonAlphabetFold`, `NearSquareRoot_CommonAlphabetIO`, `NearSquareRoot_CommonAlphabetIOPipeline`, `NearSquareRoot_CommonAlphabetIOPipelineRoute`, `NearSquareRoot_CommonAlphabetIOPipelineSource`, `NearSquareRoot_CommonAlphabetLayout`, `NearSquareRoot_CommonAlphabetLoaded`, `NearSquareRoot_CommonAlphabetMachine`, `NearSquareRoot_CommonAlphabetNumbering`, `NearSquareRoot_CommonAlphabetPublic`, `NearSquareRoot_CommonAlphabetPublicAligned`, `NearSquareRoot_CommonAlphabetPublicNumbering`, `NearSquareRoot_CommonAlphabetSimulation`, `NearSquareRoot_CommonTapes`, `NearSquareRoot_CoprimeBox`, `NearSquareRoot_FixedCandidateBoxCutoff`, `NearSquareRoot_FixedCandidateCRTBatchPriceTable`, `NearSquareRoot_FixedCandidateCRTBudget`, `NearSquareRoot_FixedCandidateCRTBudgetNative`, `NearSquareRoot_FixedCandidateCRTDirectory`, `NearSquareRoot_FixedCandidateCRTDispatch`, `NearSquareRoot_FixedCandidateCRTDispatchCases`, `NearSquareRoot_FixedCandidateCRTEffectiveHalfStage`, `NearSquareRoot_FixedCandidateCRTEffectiveSweep`, `NearSquareRoot_FixedCandidateCRTNative`, `NearSquareRoot_FixedCandidateCRTRouting`, `NearSquareRoot_FixedCandidateFrame`, `NearSquareRoot_FixedCandidateJointParameters`, `NearSquareRoot_IntegerBudget`, `NearSquareRoot_InterchangeBQuestLocal`, `NearSquareRoot_InterchangeFar`, `NearSquareRoot_InterchangeFarOuter`, `NearSquareRoot_InterchangeIncidence`, `NearSquareRoot_InterchangeLogSlack`, `NearSquareRoot_InterchangeROMAddressAffineWidthRestore`, `NearSquareRoot_InterchangeROMBinaryInterface`, `NearSquareRoot_InterchangeRectangles`, `NearSquareRoot_InterchangeSplitCompose`, `NearSquareRoot_KernelAutomatonAdd`, `NearSquareRoot_KernelAutomatonCompose`, `NearSquareRoot_KernelAutomatonEquiv`, `NearSquareRoot_KernelAutomatonPhase`, `NearSquareRoot_KernelAutomatonSearch`, `NearSquareRoot_KernelAutomatonSeries`, `NearSquareRoot_KernelColumn`, `NearSquareRoot_KernelComputableAddress`, `NearSquareRoot_KernelComputableAddressLeaves`, `NearSquareRoot_KernelComputableAddressXor`, `NearSquareRoot_KernelComputableDyadic`, `NearSquareRoot_KernelComputableMatrix`, `NearSquareRoot_KernelComputableMatrixBlock`, `NearSquareRoot_KernelComputableMatrixProduct`, `NearSquareRoot_KernelComputableSelector`, `NearSquareRoot_KernelComputableTemplateSearch`, `NearSquareRoot_KernelComputableWidthCheck`, `NearSquareRoot_KernelCyclotomicCode`, `NearSquareRoot_KernelEffectiveMixParameters`, `NearSquareRoot_KernelPassCertificate`, `NearSquareRoot_KernelPassComputableComposite`, `NearSquareRoot_KernelPassComputableRelation`, `NearSquareRoot_KernelPassComputableShape`, `NearSquareRoot_KernelPassComputableSyntax`, `NearSquareRoot_KernelPassLabelBank`, `NearSquareRoot_KernelPassRational`, `NearSquareRoot_KernelPassSearch`, `NearSquareRoot_KernelPencilDescent`, `NearSquareRoot_KernelPencilDyadicMix`, `NearSquareRoot_KernelPencilSearch`, `NearSquareRoot_KernelPencilSpectralTable`, `NearSquareRoot_KernelScaleSpectator`, `NearSquareRoot_KernelSelectorAlign`, `NearSquareRoot_KernelSelectorStream`, `NearSquareRoot_PhysicalWalshNode`, `NearSquareRoot_PhysicalWalshNodeHeader`, `NearSquareRoot_PhysicalWalshOpen`, `NearSquareRoot_PhysicalWalshPlan`, `NearSquareRoot_PhysicalWalshRelease`, `NearSquareRoot_PhysicalWalshRouterClock`, `NearSquareRoot_PhysicalWalshXorReserve`, `NearSquareRoot_PhysicalWalshXorRowEnds`, `NearSquareRoot_PrecisionActualPhaseClock`, `NearSquareRoot_PrecisionBoundedMap`, `NearSquareRoot_PrecisionButterfly`, `NearSquareRoot_PrecisionCartesian`, `NearSquareRoot_PrecisionChirpRoots`, `NearSquareRoot_PrecisionChirpTable`, `NearSquareRoot_PrecisionDigitBounds`, `NearSquareRoot_PrecisionGridPassFold`, `NearSquareRoot_PrecisionGridPassSpace`, `NearSquareRoot_PrecisionGridQuantization`, `NearSquareRoot_PrecisionInvSqrtWord`, `NearSquareRoot_PrecisionPairRows`, `NearSquareRoot_PrecisionRulers`, `NearSquareRoot_PrecisionWalshWidth`, `NearSquareRoot_ScheduleChunkControl`, `NearSquareRoot_ScheduleChunkCursors`, `NearSquareRoot_ScheduleChunkDispatch`, `NearSquareRoot_ScheduleChunkFallback`, `NearSquareRoot_ScheduleChunkGuard`, `NearSquareRoot_ScheduleChunkGuardInit`, `NearSquareRoot_ScheduleChunkPhases`, `NearSquareRoot_ScheduleChunkWholeOutput`, `NearSquareRoot_ScheduleFence`, `NearSquareRoot_ScheduleGeneratorAlphabetDigits`, `NearSquareRoot_ScheduleGeneratorBounds`, `NearSquareRoot_ScheduleGeneratorCode`, `NearSquareRoot_ScheduleGeneratorPhase`, `NearSquareRoot_ScheduleGeneratorPublicProgram`, `NearSquareRoot_ScheduleGeneratorStackRows`, `NearSquareRoot_ScheduleGeneratorSyntax`, `NearSquareRoot_ScheduleGeneratorSyntaxAddress`, `NearSquareRoot_ScheduleGeneratorSyntaxDigit`, `NearSquareRoot_ScheduleGeneratorSyntaxEntry`, `NearSquareRoot_ScheduleGeneratorSyntaxFamily`, `NearSquareRoot_ScheduleGeneratorSyntaxNumbering`, `NearSquareRoot_ScheduleGeneratorSyntaxPackEffective`, `NearSquareRoot_ScheduleGeneratorSyntaxPackInput`, `NearSquareRoot_ScheduleGeneratorSyntaxPadding`, `NearSquareRoot_ScheduleGeneratorSyntaxPublic`, `NearSquareRoot_ScheduleGeneratorSyntaxROM`, `NearSquareRoot_ScheduleGeneratorSyntaxRelease`, `NearSquareRoot_ScheduleGeneratorSyntaxSimulation`, `NearSquareRoot_ScheduleInterpreter`, `NearSquareRoot_ScheduleInterpreterCommonBlank`, `NearSquareRoot_ScheduleInterpreterFrontier`, `NearSquareRoot_ScheduleInterpreterInit`, `NearSquareRoot_ScheduleInterpreterReset`, `NearSquareRoot_ScheduleMultiplicationInputs`, `NearSquareRoot_ScheduleProgram`, `NearSquareRoot_ScheduleProgramLoad`, `NearSquareRoot_ScheduleProgramLoader`, `NearSquareRoot_ScheduleProgramReindex`, `NearSquareRoot_ScheduleRegisterLoomDeck`, `NearSquareRoot_ScheduleRegisterSelectCore`, `NearSquareRoot_ScheduleSchoolDispatch`, `NearSquareRoot_ScheduleSchoolIO`, `NearSquareRoot_ScheduleSchoolSegments`, `NearSquareRoot_ScheduleUniversal`, `NearSquareRoot_ShortWordClock`, `NearSquareRoot_ShortWordSpace`, `NearSquareRoot_ShortWordStack`, `NearSquareRoot_SynchronizedAddress`, `NearSquareRoot_SynchronizedAddressOrder`, `NearSquareRoot_SynchronizedPadding`, `NearSquareRoot_SynchronizedPermutationNativeEnvelope`, `NearSquareRoot_SynchronizedPermutationSweep`, `NearSquareRoot_SynchronizedPhysicalBits`, `NearSquareRoot_SynchronizedPhysicalFiber`, `NearSquareRoot_SynchronizedWalshLow`, `NearSquareRoot_VisitedCells`, `NearSquareRoot_WalshPadding`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002`, `Def_OAIQ684E003` and `Def_OAIQ684E004`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N007`, `OAIQ684N008`, `OAIQ684N009` and `OAIQ684N010`; the statements `OAI_Computability_NearSquareRoot_PhaseTable_prepareDilationFromMultiplier_q684`, `OAI_Computability_NearSquareRoot_ResidueFourier_scale_le_capacity_q684` and `OAI_Computability_NearSquareRoot_SynchronizedPermutationBudget_batch_index_lt_q684`; the proofs of `OAI_Computability_NearSquareRoot_ResidueFourier_scale_le_capacity_q684` and `OAI_Computability_NearSquareRoot_SynchronizedPermutationBudget_batch_index_lt_q684`.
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
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeBitLetter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable abbrev BitLetter (b : ℕ) := Fin b → Bool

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

noncomputable abbrev RoutingLabel (L q : ℕ) := Fin L → Fin q

/-- Number of positions at which two labels differ. -/
noncomputable def routingDistance {L q : ℕ} (v w : RoutingLabel L q) : ℕ :=
  ∑ i, if v i = w i then 0 else 1

/-- The pairing used to test free rectangles in the companion prime kernel. -/
noncomputable def routingGram (ℓ L q : ℕ) : Matrix (RoutingLabel L q) (RoutingLabel L q) (ZMod ℓ) :=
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

noncomputable abbrev BitLabel (L b : ℕ) := Fin L → BitLetter b

variable {L b : ℕ}

/-- Index a bit letter by the corresponding alphabet of size `2 ^ b`. -/
noncomputable def bitLetterIndex (b : ℕ) : BitLetter b ≃ Fin (2 ^ b) :=
  Fintype.equivFinOfCardEq (by simp [BitLetter])

/-- Convert each letter into an index of the Hamming Gram matrix. -/
noncomputable def bitLabelIndex (L b : ℕ) : BitLabel L b ≃ RoutingLabel L (2 ^ b) :=
  Equiv.piCongrRight fun _ => bitLetterIndex b

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonKernel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable abbrev PrimeCommonAddress (C V T : Type*) := ((C → V) × (C → V)) × T

/-- Change the two active coordinates in every column by the same pair of
maps. The spectator address is retained. -/
noncomputable def primeCommonChart (p q : V ≃ₗ[ZMod ℓ] W) :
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonSplit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def primeQueryActiveSlot (j : J) : C × (Unit ⊕ U) → C × (J ⊕ U)
  | (c, .inl _) => (c, .inl j)
  | (c, .inr u) => (c, .inr u)

/-- The other distinguished slots in each column. -/
noncomputable def primeQuerySpectatorSlot (j : J) : C × {j' : J // j' ≠ j} → C × (J ⊕ U)
  | (c, k) => (c, .inl k.val)

open scoped Classical

/-- Partition all slots according to whether query `j` acts on them. -/
noncomputable def primeQuerySlotEquiv (j : J) :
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonCoordinates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def primeCommonLabelComponents :
    (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ) :=
  (LinearEquiv.sumPiEquivProdPi _ _ _ (fun _ => ZMod ℓ)).trans
    ((LinearEquiv.piUnique _ (fun _ : Unit => ZMod ℓ)).prodCongr (LinearEquiv.refl _ _))

/-- A label basis identifies the active local slots with the common space. -/
noncomputable def primeCommonLabelMap (p : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ)) :
    (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] E := primeCommonLabelComponents.trans p.symm

/-- Paired auxiliary bases and the norm-one distinguished direction preserve
the digit dot product under the two label identifications. -/
theorem primeCommonLabelMap_pair [Fintype U]
    (B : E →ₗ[ZMod ℓ] E →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ))
    (hpq : ∀ x y, B x y = (p x).1 * (q y).1 + ∑ u, (p x).2 u * (q y).2 u)
    (x y : Unit ⊕ U → ZMod ℓ) :
    B (primeCommonLabelMap p x) (primeCommonLabelMap q y) = dotProduct x y := by
  rw [hpq]
  simp only [primeCommonLabelMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change x (.inl ()) * y (.inl ()) + ∑ u, x (.inr u) * y (.inr u) = ∑ i, x i * y i
  simp [Fintype.sum_sum_type]

/-- Both spectator tuples, indexed by the distinguished slots other than `j`. -/
noncomputable abbrev PrimeCommonSpectators (C : Type*) {J : Type*} (j : J) (ℓ : ℕ) :=
  (C × {k : J // k ≠ j} → ZMod ℓ) × (C × {k : J // k ≠ j} → ZMod ℓ)

/-- Pack both input halves into the active pair of vectors in every column
and the unused addresses. -/
noncomputable def primeCommonQueryPack (j : J) :
    ((C × (J ⊕ U) → ZMod ℓ) × (C × (J ⊕ U) → ZMod ℓ)) ≃
      PrimeCommonAddress C (Unit ⊕ U → ZMod ℓ) (PrimeCommonSpectators C j ℓ) :=
  let e := ((primeQuerySlotEquiv j).symm.arrowCongr (Equiv.refl (ZMod ℓ))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.curry _ _ _).prodCongr (Equiv.refl _)))
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

/-- `S_{v,j}` and `T_{v,j}` use the same coordinate permutation on ordinary
inputs and outputs. Only the choice of active slot depends on `j`. -/
noncomputable def primeCommonQueryChart (j : J) (p q : (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] E) :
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointAuxiliary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable abbrev EndpointDigitPairs (C I L : Type*) := (C → I → L) × (C → I → L)

variable {C J U L H R : Type*}

/-- Separate all distinguished coordinates from all auxiliary coordinates. -/
noncomputable def endpointDigitSplit : EndpointDigitPairs C (J ⊕ U) L ≃
    EndpointDigitPairs C J L × EndpointDigitPairs C U L where
  toFun x := ((fun c j => x.1 c (.inl j), fun c j => x.2 c (.inl j)),
    (fun c u => x.1 c (.inr u), fun c u => x.2 c (.inr u)))
  invFun x := (fun c => Sum.elim (x.1.1 c) (x.2.1 c), fun c => Sum.elim (x.1.2 c) (x.2.2 c))
  left_inv x := by ext c i <;> cases i <;> rfl
  right_inv _ := rfl

/-- The common auxiliary chart keeps every distinguished coordinate intact. -/
noncomputable def endpointAuxChart (e : EndpointDigitPairs C U L ≃ H × R) :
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
noncomputable def endpointResidualQueryChart {m : ℕ} (j : Fin (m+1)) :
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
noncomputable def endpointQueryPhysicalChart {m : ℕ} {E : Type*} (j : Fin (m+1))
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

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonChartAgreement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Curry both tuples of ordinary addresses by columns. -/
noncomputable def endpointDigitCurry :
    ((C × J → L) × (C × J → L)) ≃ EndpointDigitPairs C J L :=
  (Equiv.curry _ _ _).prodCongr (Equiv.curry _ _ _)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonQuery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem toMatrixEntry_instances {I : Type*} (d d' : DecidableEq I) (f f' : Fintype I)
    (L : (I → K) →ₗ[K] (I → K)) (o i : I) :
    (@LinearMap.toMatrix' K _ I I d f L) o i = (@LinearMap.toMatrix' K _ I I d' f' L) o i := by
  cases Subsingleton.elim d d'
  cases Subsingleton.elim f f'
  rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCyclotomicExtension
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable abbrev PrimeCyclotomicExtension (ζ : R) (p a : ℕ) :=
  AdjoinRoot (X ^ (p ^ a) - C ζ)

/-- The generator whose `p^a`-th power is the specified base root. -/
noncomputable abbrev primeCyclotomicRoot (ζ : R) (p a : ℕ) : PrimeCyclotomicExtension ζ p a :=
  AdjoinRoot.root _

omit [Fact p.Prime] in
theorem primeCyclotomicRoot_pow (ζ : R) (a : ℕ) :
    primeCyclotomicRoot ζ p a ^ (p ^ a) = algebraMap R _ ζ := by
  rw [AdjoinRoot.algebraMap_eq, ← sub_eq_zero, ← AdjoinRoot.eval₂_root,
    eval₂_sub, eval₂_C, eval₂_pow, eval₂_X]

/-- A basis of exactly `p^a` coefficient components for restriction of scalars. -/
noncomputable def primeCyclotomicBasis [Nontrivial R] (ζ : R) (a : ℕ) :
    Module.Basis (Fin (p ^ a)) R (PrimeCyclotomicExtension ζ p a) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C ζ (pow_ne_zero a (Fact.out : p.Prime).ne_zero))).basis.reindex
    (finCongr (natDegree_X_pow_sub_C (R := R)))

/-- The cyclotomic relation and invertibility of the prime give the exact order
after any specialization to a nontrivial ring. -/
theorem primeCyclotomicRoot_map_primitive {ζ : R} (a : ℕ)
    (hp : IsUnit (p : R)) (hpow : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0)
    {S : Type*} [CommRing S] [Nontrivial S] (φ : PrimeCyclotomicExtension ζ p a →+* S) :
    IsPrimitiveRoot (φ (primeCyclotomicRoot ζ p a)) (p ^ (a + 1)) := by
  let ψ := φ.comp (algebraMap R (PrimeCyclotomicExtension ζ p a))
  have he : φ (primeCyclotomicRoot ζ p a) ^ (p ^ a) = ψ ζ := by
    rw [← map_pow, primeCyclotomicRoot_pow]
    rfl
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow
  · rw [he]
    intro hz
    have hx := congrArg ψ hsum
    simp only [map_sum, map_pow, hz, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at hx
    exact (by simpa using (hp.map ψ).ne_zero : (p : S) ≠ 0) hx
  · rw [pow_succ, pow_mul, he, ← map_pow, hpow, map_one]

/-- The consecutive powers of the new root give pairwise unit differences,
including over base rings with nontrivial residue characteristics. -/
theorem primeCyclotomicNodes_pairwise_of_sum {ζ : R} (a : ℕ)
    (hp : IsUnit (p : R)) (hpow : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) {W : ℕ} (hW : W ≤ p ^ (a + 1)) :
    Pairwise (fun i j : Fin W => IsUnit
      (primeCyclotomicRoot ζ p a ^ i.val - primeCyclotomicRoot ζ p a ^ j.val)) := by
  classical
  intro i j hij
  by_contra h
  obtain ⟨I, hI, hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
  let : I.IsMaximal := hI
  let φ := Ideal.Quotient.mk I
  have hm' := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have eq : φ (primeCyclotomicRoot ζ p a) ^ i.val = φ (primeCyclotomicRoot ζ p a) ^ j.val := by
    simpa only [map_sub, map_pow, sub_eq_zero] using hm'
  exact hij (Fin.ext ((primeCyclotomicRoot_map_primitive a hp hpow hsum φ).pow_inj
    (i.isLt.trans_le hW) (j.isLt.trans_le hW) eq))

theorem adjoinRoot_nontrivial_of_monic_Q556 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

theorem primeCyclotomicExtension_nontrivial [Nontrivial R] (ζ : R) (a : ℕ) :
    Nontrivial (PrimeCyclotomicExtension ζ p a) := by
  have hpos := pow_pos (Fact.out : p.Prime).pos a
  apply adjoinRoot_nontrivial_of_monic_Q556 (monic_X_pow_sub_C ζ hpos.ne')
  exact natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_X_pow_sub_C])

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def normOneSplit (f : E →ₗ[K] K) (d : E) (hd : f d = 1) :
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
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectanglePairing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

end BitRoutingGeometry
end

end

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

namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

noncomputable abbrev Space := Fin G.D → ZMod ℓ
noncomputable abbrev AuxSpace := Fin (G.D-1) → ZMod ℓ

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
noncomputable def labelCharts (v : BitLabel L b) : G.LabelCharts v := Classical.choice <| by
  have h := exists_primeEndpointLabelCharts G.form G.nondegenerate G.symm (G.vector v)
    (G.vector_self v)
  have hdim : finrank (ZMod ℓ) (Fin G.D → ZMod ℓ) = G.D := by simp
  rw [hdim] at h
  obtain ⟨p,q,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨⟨p,q,h₁,h₂,h₃,h₄⟩⟩

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleTransfer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem dim_pos : 0 < G.D := by
  by_contra! h
  have : IsEmpty (Fin G.D) := isEmpty_iff.mpr fun i => by have := i.isLt; omega
  let v : BitLabel L b := fun _ _ => false
  have hv := G.vector_self v
  have he : G.vector v = 0 := Subsingleton.elim _ _
  simp [he] at hv

/-- Move the ordinary active slots and spectators into common coordinates. -/
noncomputable def queryChart {m : ℕ} (f : ℕ) (j : Fin m) (v : BitLabel L b) :=
  primeCommonQueryChart (C := Fin f) j
    (primeCommonLabelMap (G.labelCharts v).first) (primeCommonLabelMap (G.labelCharts v).second)

end BitRoutingGeometry

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary query on the diagonal label blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry
variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- Matrix entries are independent of the chosen finite enumeration and decision procedure. -/
theorem toMatrixEntry_congr {K I : Type*} [CommRing K]
    (d d' : DecidableEq I) (f f' : Fintype I) (M : Module.End K (I → K)) (x y : I) :
    (@LinearMap.toMatrix' K _ I I d f M) x y = (@LinearMap.toMatrix' K _ I I d' f' M) x y := by
  cases Subsingleton.elim d d'
  cases Subsingleton.elim f f'
  rfl

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Standard conversion for two input strings and one output. Specialized to Boolean letters.
Costs linear. -/

namespace Interface
open Code

noncomputable def outList : Cmd :=
  .look 0 fun v => .join (.pop 0) <| match v with
  | some .node =>
    .look 0 fun v => .join (.pop 0) <| match v with
    | some (.bit b) => .join (.again 0) (.push 0 (.bit b))
    | _ => .pass
  | _ => .pass

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Asymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The exponent in the uniform multiplication bound

Here `T n` is a single worst-case step count. Constants and length thresholds
may depend on the accuracy requested for the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter
open scoped Topology

/-- Compare the binary ceiling logarithm used in the P192 machine accounting
with the positive logarithmic scale in the asymptotic statement. -/
theorem clog_le_logScale {n : ℕ} (hn : 0 < n) :
    (max 1 (Nat.clog 2 n) : ℕ) ≤ (1 + (Real.log 2)⁻¹) * logScale n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  have h2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := (2 : ℝ)) (by norm_num) hn')).le
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · unfold logScale
    nlinarith [mul_nonneg h2 hlog]
  · rw [← Real.natCeil_logb_natCast]
    norm_num only [Nat.cast_ofNat] at *
    refine hceil.trans ?_
    unfold logScale Real.logb
    rw [div_eq_mul_inv]
    nlinarith

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on live stacks in a structured program

A run certificate carries a common absolute height for data registers and a
bound on the number of additional return addresses. A join pays for a return
address throughout its left child. Tail calls and the right child of a join
reuse the caller's return depth.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication

/-- Space-aware execution of P192 structured stack programs. A short segment
can be certified from its exact time when every stack has sufficient headroom. -/
inductive BoundedRun {A : Type} (cap : ℕ) :
    ℕ → Scope A → Prog A → Reg A → ℕ → Reg A → Prop
  | clock {depth Γ c r n s} (run : Prog.Run Γ c r n s)
      (data : ∀ i, (r i).length + n ≤ cap) (ret : n ≤ depth) :
      BoundedRun cap depth Γ c r n s
  | pass {depth Γ r} (data : ∀ j, (r j).length ≤ cap) :
      BoundedRun cap depth Γ .pass r 1 r
  | pop {depth Γ i r} (data : ∀ j, (r j).length ≤ cap) :
      BoundedRun cap depth Γ (.pop i) r 1 (Function.update r i (r i).tail)
  | push {depth Γ i x r} (data : ∀ j, ((Function.update r i (x :: r i)) j).length ≤ cap) :
      BoundedRun cap depth Γ (.push i x) r 1 (Function.update r i (x :: r i))
  | look {depth Γ i c r n s} (child : BoundedRun cap depth Γ (c (r i).head?) r n s) :
      BoundedRun cap depth Γ (.look i c) r (1 + n) s
  | join {depth leftDepth Γ c d r n s m t}
      (left : BoundedRun cap leftDepth Γ c r n s) (right : BoundedRun cap depth Γ d s m t)
      (reserve : leftDepth + 1 ≤ depth) :
      BoundedRun cap depth Γ (.join c d) r (1 + n + 1 + m) t
  | tie {depth Γ c r n s} (child : BoundedRun cap depth (c :: Γ) c r n s) :
      BoundedRun cap depth Γ (.tie c) r (1 + n) s
  | again {depth Γ i c r n s} (lookup : Γ[i]? = some c)
      (child : BoundedRun cap depth (Γ.drop i) c r n s) :
      BoundedRun cap depth Γ (.again i) r (1 + n) s

namespace BoundedRun

variable {A : Type} {cap depth cap' depth' : ℕ} {Γ : Scope A} {c : Prog A}
  {r s : Reg A} {n : ℕ}

theorem run (h : BoundedRun cap depth Γ c r n s) : Prog.Run Γ c r n s := by
  induction h with
  | clock run _ _ => exact run
  | pass _ => exact .pass
  | pop _ => exact .pop
  | push _ => exact .push
  | look _ ih => exact .look ih
  | join _ _ _ ih jh => exact .join ih jh
  | tie _ ih => exact .tie ih
  | again eq _ ih => exact .again eq ih

theorem start (h : BoundedRun cap depth Γ c r n s) (i : ℕ) : (r i).length ≤ cap := by
  induction h with
  | clock _ data _ => exact (Nat.le_add_right ..).trans (data i)
  | pass data => exact data i
  | pop data => exact data i
  | @push _ _ j x r data =>
    specialize data i
    by_cases hj : i = j
    · subst j
      simp only [Function.update_self, List.length_cons] at data
      omega
    · simpa [Function.update_of_ne hj] using data
  | look _ ih => exact ih
  | join _ _ _ ih _ => exact ih
  | tie _ ih => exact ih
  | again _ _ ih => exact ih

open _root_.OAI.Computability.IntegerMultiplication.Code.Task (runBound)

theorem finish (h : BoundedRun cap depth Γ c r n s) (i : ℕ) : (s i).length ≤ cap := by
  induction h with
  | clock run data _ => exact (runBound run i).trans (data i)
  | pass data => exact data i
  | push data => exact data i
  | @pop _ _ j r data =>
    by_cases hj : i = j
    · subst j
      simp only [Function.update_self, List.length_tail]
      exact (Nat.sub_le _ _).trans (data i)
    · simpa [Function.update_of_ne hj] using data i
  | look _ ih => exact ih
  | join _ _ _ _ ih => exact ih
  | tie _ ih => exact ih
  | again _ _ ih => exact ih

theorem mono (h : BoundedRun cap depth Γ c r n s) (hc : cap ≤ cap') (hd : depth ≤ depth') :
    BoundedRun cap' depth' Γ c r n s := by
  induction h generalizing depth' with
  | clock run data ret => exact .clock run (fun i => (data i).trans hc) (ret.trans hd)
  | pass data => exact .pass (fun j => (data j).trans hc)
  | push data => exact .push (fun j => (data j).trans hc)
  | pop data => exact .pop (fun j => (data j).trans hc)
  | look _ ih => exact .look (ih hd)
  | join _ _ reserve ih jh => exact .join (ih le_rfl) (jh hd) (reserve.trans hd)
  | tie _ ih => exact .tie (ih hd)
  | again lookup _ ih => exact .again lookup (ih hd)

end BoundedRun

open IntegerMultiplication.Code

/-- Time budget and absolute stack bounds for a computation on a deck of trees. -/
noncomputable def BoundedFits (env : Env) (c : Cmd) (r s : Deck) (time cap depth : ℕ) : Prop :=
  ∃ n ≤ time, BoundedRun cap depth env c (letters r) n (letters s)

namespace BoundedFits

variable {env : Env} {c d : Cmd} {r s t : Deck} {n m cap depth leftDepth : ℕ}

theorem fits (h : BoundedFits env c r s n cap depth) : Fits env c r s n := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, h.run⟩

theorem of_fits (h : Fits env c r s n) (data : ∀ i, (letters r i).length + n ≤ cap)
    (ret : n ≤ depth) : BoundedFits env c r s n cap depth := by
  obtain ⟨t, ht, run⟩ := h
  exact ⟨t, ht, .clock run (fun i => (Nat.add_le_add_left ht _).trans (data i)) (ht.trans ret)⟩

theorem mono {time' cap' depth' : ℕ} (h : BoundedFits env c r s n cap depth)
    (ht : n ≤ time') (hc : cap ≤ cap') (hd : depth ≤ depth') :
    BoundedFits env c r s time' cap' depth' := by
  obtain ⟨t, bound, run⟩ := h
  exact ⟨t, bound.trans ht, run.mono hc hd⟩

theorem join (h : BoundedFits env c r s n cap leftDepth) (g : BoundedFits env d s t m cap depth)
    (reserve : leftDepth + 1 ≤ depth) : BoundedFits env (.join c d) r t (n + m + 2) cap depth := by
  obtain ⟨a, ha, first⟩ := h
  obtain ⟨b, hb, second⟩ := g
  exact ⟨1 + a + 1 + b, by omega, .join first second reserve⟩

theorem tie (h : BoundedFits (c :: env) c r s n cap depth) :
    BoundedFits env (.tie c) r s (n + 1) cap depth := by
  obtain ⟨a, ha, child⟩ := h
  exact ⟨1 + a, by omega, .tie child⟩

theorem again0 (h : BoundedFits (c :: env) c r s n cap depth) :
    BoundedFits (c :: env) (.again 0) r s (n + 1) cap depth := by
  obtain ⟨a, ha, child⟩ := h
  exact ⟨1 + a, by omega, .again (c := c) (by simp) (by simpa using child)⟩

end BoundedFits

/-- One command and one absolute constant work for all instances and every
bounded parked deck. The parked deck's initial height is charged separately. -/
noncomputable def BoundedTask {I : Type*} (time space : I → ℕ) (input output : I → Tree) : Prop :=
  ∃ c : Cmd, ∃ C : ℕ, ∀ i env r base, (∀ j, (letters r j).length ≤ base) →
    BoundedFits env c (pile 0 (input i) r) (pile 0 (output i) r)
      (C * (time i + 1)) (base + C * (space i + 1)) (C * (space i + 1))

namespace BoundedTask

variable {I J : Type*} {time space time' space' : I → ℕ} {input middle output : I → Tree}

/-- Restrict a single command to a reindexed family of inputs. -/
theorem on (h : BoundedTask time space input output) (f : J → I) :
    BoundedTask (fun j => time (f j)) (fun j => space (f j))
      (fun j => input (f j)) (fun j => output (f j)) := by
  obtain ⟨c, C, h⟩ := h
  exact ⟨c, C, fun j => h (f j)⟩

theorem conform {input' output' : I → Tree} (h : BoundedTask time space input output)
    (ht : ∀ i, time i = time' i) (hs : ∀ i, space i = space' i)
    (hin : ∀ i, input i = input' i) (hout : ∀ i, output i = output' i) :
    BoundedTask time' space' input' output' := by
  simpa only [funext ht, funext hs, funext hin, funext hout] using h

/-- Change both resource estimates by uniform constant factors. -/
theorem bound (h : BoundedTask time space input output) (T S : ℕ)
    (ht : ∀ i, time i + 1 ≤ T * (time' i + 1))
    (hs : ∀ i, space i + 1 ≤ S * (space' i + 1)) :
    BoundedTask time' space' input output := by
  obtain ⟨c, C, hc⟩ := h
  refine ⟨c, C * max T S, fun i env r base hr => ?_⟩
  have t := (Nat.mul_le_mul_left C (ht i)).trans (Nat.mul_le_mul_left C
    (Nat.mul_le_mul_right (time' i + 1) (le_max_left T S)))
  have s := (Nat.mul_le_mul_left C (hs i)).trans (Nat.mul_le_mul_left C
    (Nat.mul_le_mul_right (space' i + 1) (le_max_right T S)))
  rw [← Nat.mul_assoc] at t s
  exact (hc i env r base hr).mono t (Nat.add_le_add_left s _) s

theorem mono (h : BoundedTask time space input output)
    (ht : ∀ i, time i ≤ time' i) (hs : ∀ i, space i ≤ space' i) :
    BoundedTask time' space' input output :=
  h.bound 1 1 (fun i => by simpa using ht i) (fun i => by simpa using hs i)

/-- Sequential commands pay both times and reuse their decks. The left command
returns to the right one using a single additional saved return address. -/
theorem compose (h : BoundedTask time space input middle)
    (g : BoundedTask time' space' middle output) :
    BoundedTask (fun i => time i + time' i) (fun i => max (space i) (space' i)) input output := by
  obtain ⟨c, C, hc⟩ := h
  obtain ⟨d, D, hd⟩ := g
  refine ⟨c.join d, C + D + 2, fun i env r base hr => ?_⟩
  let maxSpace := max (space i) (space' i)
  have s1 : C * (space i + 1) + 1 ≤ (C + D + 2) * (maxSpace + 1) := by
    have u := Nat.mul_le_mul_left C (Nat.succ_le_succ (le_max_left (space i) (space' i)))
    change C * (space i + 1) ≤ C * (maxSpace + 1) at u
    simp only [Nat.add_mul, Nat.two_mul]
    omega
  have s2 : D * (space' i + 1) ≤ (C + D + 2) * (maxSpace + 1) := by
    have u := Nat.mul_le_mul_left D (Nat.succ_le_succ (le_max_right (space i) (space' i)))
    change D * (space' i + 1) ≤ D * (maxSpace + 1) at u
    simp only [Nat.add_mul]
    omega
  have first := (hc i env r base hr).mono le_rfl
    (Nat.add_le_add_left (Nat.le_of_lt s1) base) le_rfl
  have second := (hd i env r base hr).mono le_rfl (Nat.add_le_add_left s2 base) s2
  apply (first.join second s1).mono _ le_rfl le_rfl
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul]
  omega

/-- Both the initial input and a short command can be charged to its space.
The constant in the time bound is uniform over inputs. -/
theorem of_time {I : Type*} {time : I → ℕ} {input output : I → Tree}
    (h : Code.Task time input output) :
    BoundedTask time (fun i => (input i).count + time i) input output := by
  obtain ⟨c, C, hc⟩ := h
  refine ⟨c, C + 1, fun i env r base hr => ?_⟩
  have space : C * (time i + 1) + (input i).count ≤ (C + 1) * ((input i).count + time i + 1) := by
    simp only [Nat.succ_mul, Nat.mul_add, Nat.mul_one]
    omega
  have g := BoundedFits.of_fits (hc i env r)
    (cap := base + ((C + 1) * ((input i).count + time i + 1))) (depth := (C + 1) * ((input i).count + time i + 1))
    (fun j => by
      by_cases hj : j = 0
      · subst j
        rw [letters_here, List.length_append, Tree.spell_length]
        have := hr 0
        omega
      · rw [pile_far _ _ (Ne.symm hj)]
        have := hr j
        omega)
    (by omega)
  exact g.mono (Nat.mul_le_mul_right _ (by omega)) le_rfl le_rfl

end BoundedTask

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

/-- The letters of every live register fit the supplied absolute cap. -/
noncomputable def DeckCap (cap : ℕ) (r : Deck) : Prop := ∀ j, (letters r j).length ≤ cap

theorem DeckCap.mono {cap cap' : ℕ} {r : Deck} (h : DeckCap cap r)
    (hcap : cap ≤ cap') : DeckCap cap' r := fun j => (h j).trans hcap

theorem DeckCap.pile {base : ℕ} {r : Deck} (h : DeckCap base r) (i : ℕ) (x : Tree) :
    DeckCap (base + x.count) (pile i x r) := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [letters_here, List.length_append, Tree.spell_length]
    have := h i
    omega
  · rw [pile_far i j (Ne.symm hj)]
    exact (h j).trans (Nat.le_add_right ..)

theorem DeckCap.exposeFork {cap i : ℕ} {x y : Tree} {r : Deck}
    (hc : DeckCap cap (Code.pile i (.fork x y) r)) : DeckCap cap (Code.pile i x (Code.pile i y r)) := by
  intro j
  have hj := hc j
  by_cases hji : j = i
  · subst j
    simp only [letters_here, List.length_append, Tree.spell_length, Tree.count] at *
    omega
  · simpa only [pile_far i j (Ne.symm hji)] using hj

/-- Decode the outer event pair and its Boolean tag without inspecting the payload. -/
noncomputable def decodeBit (c d : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun b => bif b then d else c) .pass)

namespace BoundedFits

theorem pack (x y : Tree) (r : Deck) (i : ℕ) (env : Env) {cap depth : ℕ}
    (hc : DeckCap cap (pile i (.fork x y) r)) :
    BoundedFits env (Code.pack i) (pile i x (pile i y r)) (pile i (.fork x y) r)
      1 cap depth := by
  have he : Function.update (letters (pile i x (pile i y r))) i
      (.node :: letters (pile i x (pile i y r)) i) = letters (pile i (.fork x y) r) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [Tree.spell, List.append_assoc]
    · simp [pile_far _ _ (Ne.symm hj), Function.update_of_ne hj]
  refine ⟨1, le_rfl, ?_⟩
  rw [← he]
  exact .push (by rw [he]; exact hc)

theorem lowSplit {r s t : Reg Ltr} {e : Ltr} {i : ℕ} {l : List Ltr}
    {env : Env} {f : Option Ltr → Cmd} {n cap depth : ℕ}
    (he : r i = e :: l) (hr : Function.update r i l = s)
    (child : BoundedRun cap depth env (f (some e)) s n t)
    (data : ∀ j, (r j).length ≤ cap) (hd : 1 ≤ depth) :
    BoundedRun cap depth env (.look i fun o => .join (.pop i) (f o)) r (1+(1+1+1+n)) t := by
  apply BoundedRun.look
  rw [he, List.head?_cons]
  have pop : BoundedRun cap 0 env (.pop i) r 1 (Function.update r i l) := by
    convert BoundedRun.pop (Γ := env) (r := r) (i := i) data using 1
    all_goals try with_reducible_and_instances rfl
    simp [he]
  exact .join pop (hr ▸ child) hd

theorem bit {b : Bool} {r s : Deck} {i : ℕ} {c : Bool → Cmd} {d : Cmd} {n cap depth : ℕ}
    {env : Env} (h : BoundedFits env (c b) r s n cap depth)
    (hc : DeckCap cap (pile i (.atom b) r)) (hd : 1 ≤ depth) :
    BoundedFits env (splitRoot i c d) (pile i (.atom b) r) s (n+4) cap depth := by
  obtain ⟨t, ht, child⟩ := h
  refine ⟨1+(1+1+1+t), by omega, ?_⟩
  unfold splitRoot
  apply lowSplit (e := .bit b) (l := letters r i) _ _ child hc hd
  · rw [letters_here]; rfl
  · funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj, pile_far _ _ (Ne.symm hj)]

theorem pair {x y : Tree} {r s : Deck} {i : ℕ} {c : Bool → Cmd} {d : Cmd} {n cap depth : ℕ}
    {env : Env} (h : BoundedFits env d (pile i x (pile i y r)) s n cap depth)
    (hc : DeckCap cap (pile i (.fork x y) r)) (hd : 1 ≤ depth) :
    BoundedFits env (splitRoot i c d) (pile i (.fork x y) r) s (n+4) cap depth := by
  obtain ⟨t, ht, child⟩ := h
  refine ⟨1+(1+1+1+t), by omega, ?_⟩
  unfold splitRoot
  apply lowSplit (e := .node) (l := letters (pile i x (pile i y r)) i) _ _ child hc hd
  · simp [Tree.spell, List.append_assoc]
  · funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj, pile_far _ _ (Ne.symm hj)]

theorem decodeBit {b : Bool} {x : Tree} {r s : Deck} {c d : Cmd} {n cap depth : ℕ}
    {env : Env} (h : BoundedFits env (bif b then d else c) (pile 0 x r) s n cap depth)
    (hc : DeckCap cap (pile 0 (.fork (.atom b) x) r)) (hd : 1 ≤ depth) :
    BoundedFits env (Space.decodeBit c d) (pile 0 (.fork (.atom b) x) r) s (n+8) cap depth :=
  pair (bit h hc.exposeFork hd) hc hd

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPassFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single stack program for consecutive phase-table passes

The unswept suffix of the forest determines the pass index in the correctness
proof. The program traverses the supplied tables, so the number of passes and
their indices do not occur in its finite control.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication.Code
open IntegerMultiplication.Code.Task (forest foldCost)

theorem indexedFoldCost (f : ℕ → ℕ) (n : ℕ) :
    foldCost (fun j _ => f j) (List.range n) = (∑ j ∈ Finset.range n, (f j + 1)) + 1 := by
  have hs (l : List ℕ) : foldCost (fun j _ => f j) l = costSum (fun j => f j + 1) l + 1 := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [foldCost, costSum_cons, ih]; omega
  rw [hs]
  congr 1

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPassSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space of the phase-table sweep

The rightmost recursive call is in tail position. Each step sees the unprocessed
table forest parked on register 1 and returns its new prefix stream on register 0.
The space bound charges the largest prefix stream and workspace and the total
size of the tables. The sum of the times of the passes only enters the time bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code
open IntegerMultiplication.Code.Task (forest foldCost sweepBody)

theorem forest_range_suffix (f : ℕ → Tree) (j n : ℕ) :
    (forest f (List.range' j n)).count ≤ (forest f (List.range (j+n))).count := by
  have eq : List.range (j+n) = List.range j ++ List.range' j n := by
    simp only [List.range_eq_range']
    simpa only [Nat.zero_add] using
      (List.range'_append_1 (s := 0) (m := j) (n := n)).symm
  rw [eq, Task.forest_count, Task.forest_count, costSum_cat, List.length_append]
  omega

/-- The same bounded command handles every table, including tables on different
inputs. The indexed sweep preserves a common bound on all live prefix streams,
the entire table forest, and the per-pass scratch and return stacks. -/
theorem BoundedTask.indexedPasses {I : Type*} (d : I → ℕ) (table state : I → ℕ → Tree)
    (cost space : I → ℕ → ℕ) (volume : I → ℕ)
    (step : BoundedTask (fun x : (i : I) × Fin (d i) => cost x.1 x.2.val)
      (fun x => space x.1 x.2.val)
      (fun x => .fork (table x.1 x.2.val) (state x.1 x.2.val))
      (fun x => state x.1 (x.2.val + 1)))
    (hforest : ∀ i, (forest (table i) (List.range (d i))).count ≤ volume i)
    (hstate : ∀ i j, j ≤ d i → (state i j).count ≤ volume i)
    (hspace : ∀ i j, j < d i → space i j ≤ volume i) :
    BoundedTask (fun i => (∑ j ∈ Finset.range (d i), (cost i j + (table i j).count + 1)) + 1)
      volume (fun i => .fork (forest (table i) (List.range (d i))) (state i 0))
      (fun i => state i (d i)) := by
  obtain ⟨cmd, C, H⟩ := step
  let m := sweepBody cmd
  refine ⟨splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie m)), 120+C, ?_⟩
  intro i E r base hr
  have baseCap : DeckCap base r := hr
  let V := volume i
  let depth := (120+C)*(V+1)
  let cap := base + depth
  let wc := fun j (_ : List ℕ) => cost i j + (table i j).count
  have roomy : 100 * (V+1) + C * (V+1) + 1 ≤ depth := by
    dsimp [depth]; rw [Nat.add_mul]; omega
  have suffix (j n : ℕ) (eq : j + n = d i) :
      (forest (table i) (List.range' j n)).count ≤ V := by
    exact (forest_range_suffix (table i) j n).trans (eq ▸ hforest i)
  have loop (n j : ℕ) (eq : j+n = d i) :
      BoundedFits (m :: E) m
        (pile 1 (forest (table i) (List.range' j n)) (pile 0 (state i j) r))
        (pile 0 (state i (d i)) r)
        ((60+C) * foldCost wc (List.range' j n)) cap depth := by
    induction n generalizing j with
    | zero =>
      simp only [Nat.add_zero] at eq
      subst j
      simp only [List.range'_zero, Task.forest_nil, foldCost]
      have hs := hstate i (d i) le_rfl
      have f := fits_bit (b := false) (c := fun _ => Prog.pass)
        (d := (move 1 0 2).join ((pack 0).join (cmd.join (.again 0))))
        (i := 1) (Fits.pass (env := m :: E) (pile 0 (state i (d i)) r))
      apply (BoundedFits.of_fits f (cap := cap) (depth := depth) ?_ ?_).mono _ le_rfl le_rfl
      · intro a
        have h := ((baseCap.pile 0 (state i (d i))).pile 1 (.atom false)) a
        change (letters _ a).length ≤ base + (state i (d i)).count + 1 at h
        dsimp only [cap, V] at *; omega
      · omega
      · omega
    | succ n ih =>
      have lt : j < d i := by omega
      have next : j+1+n = d i := by omega
      let tail := forest (table i) (List.range' (j+1) n)
      have ft := suffix j (n+1) eq
      rw [List.range'_succ, Task.forest_cons] at ft
      change (table i j).count + tail.count + 1 ≤ V at ft
      have hs : (state i j).count ≤ V := hstate i j lt.le
      have ht : space i j ≤ V := hspace i j lt
      have parked := baseCap.pile 1 tail
      have primary := baseCap.pile 0 (state i j)
      have initial := primary.pile 1 (.fork (table i j) tail)
      have moved := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide)
        (table i j) (m :: E) (pile 1 tail (pile 0 (state i j) r))
      have mv : BoundedFits _ _ _ _ _ cap (depth-1) := BoundedFits.of_fits moved
        (fun a => by
          have h := ((primary.pile 1 tail).pile 1 (table i j)) a
          dsimp only [cap]
          omega) (by omega)
      rw [pile_comm 1 tail r 0 (state i j) (by decide)] at mv
      have packFit := fits_pack (table i j) (state i j) (pile 1 tail r) 0 (m :: E)
      have pk : BoundedFits _ _ _ _ _ cap (depth-1) := BoundedFits.of_fits packFit
        (fun a => by
          have h := ((parked.pile 0 (state i j)).pile 0 (table i j)) a
          dsimp only [cap]
          omega) (by omega)
      have cb := H ⟨i,⟨j,lt⟩⟩ (m :: E) (pile 1 tail r) (base+tail.count) parked
      change BoundedFits _ _ _ _ (C*(cost i j+1))
        (base + tail.count + C*(space i j+1)) (C*(space i j+1)) at cb
      have sc : C*(space i j+1) ≤ C*(V+1) := Nat.mul_le_mul_left C (by omega)
      have child := cb.mono le_rfl (show _ ≤ cap by dsimp only [cap]; omega)
        (show _ ≤ depth-1 by omega)
      have tailRun := (ih (j+1) next).again0
      change BoundedFits _ _ (pile 1 tail (pile 0 (state i (j+1)) r)) _ _ _ _ at tailRun
      rw [pile_comm 1 tail r 0 (state i (j+1)) (by decide)] at tailRun
      have reserve : depth-1+1 ≤ depth := by omega
      have pass := mv.join (pk.join (child.join tailRun reserve) reserve) reserve
      rw [← pile_comm 1 tail r 0 (state i j) (by decide)] at pass
      have inside := BoundedFits.pair (c := fun _ => .pass) pass
        (show DeckCap cap (pile 1 (.fork (table i j) tail) (pile 0 (state i j) r)) from
          fun a => by
            have h := initial a
            change _ ≤ base + (state i j).count + ((table i j).count + tail.count + 1) at h
            dsimp only [cap]; omega)
        (show 1 ≤ depth by omega)
      rw [List.range'_succ, Task.forest_cons]
      refine inside.mono ?_ le_rfl le_rfl
      simp only [foldCost, wc, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
  let full := forest (table i) (List.range (d i))
  have sf : full.count ≤ V := hforest i
  have ss : (state i 0).count ≤ V := hstate i 0 (Nat.zero_le _)
  have primary := baseCap.pile 0 (state i 0)
  have outer := BoundedFits.of_fits
    (fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide) full E (pile 0 (state i 0) r))
    (cap := cap) (depth := depth-1)
    (fun a => by have h := (primary.pile 0 full) a; dsimp only [cap]; omega)
    (by omega)
  have go := (loop (d i) 0 (by omega)).tie
  rw [← List.range_eq_range'] at go
  have final := BoundedFits.pair (c := fun _ => .pass) (outer.join go (by omega))
    (show DeckCap cap (pile 0 (.fork full (state i 0)) r) from fun a => by
      have h := (baseCap.pile 0 (.fork full (state i 0))) a
      dsimp only [Tree.count] at h; dsimp only [cap]; omega)
    (show 1 ≤ depth by omega)
  refine final.mono ?_ le_rfl le_rfl
  have fc := Task.foldCost_add (table i) (cost i) (List.range (d i))
  change foldCost wc _ = _ + full.count at fc
  dsimp only
  rw [← FixedPoint.indexedFoldCost (fun j => cost i j + (table i j).count)]
  change _ ≤ (120+C)*(foldCost wc _ + 1)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedIndexedSweep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Indexed layer sweeps with separate time and workspace estimates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication.Code
open IntegerMultiplication.Code.Task (forest)

/-- Execute a uniform layer program at every table. The table forest is traversed
once. Its total volume contributes once to time, and the live workspace only needs
the maximum of the layer costs in space. -/
theorem BoundedTask.indexedSweep {I : Type*} (d : I → ℕ) (table state : I → ℕ → Tree)
    (a V work : I → ℕ)
    (step : BoundedTask (fun x : (i : I) × Fin (d i) => a x.1)
      (fun x => work x.1)
      (fun x => .fork (table x.1 x.2.val) (state x.1 x.2.val))
      (fun x => state x.1 (x.2.val+1)))
    (hforest : ∀ i, (forest (table i) (List.range (d i))).count ≤ V i)
    (hstate : ∀ i j, j ≤ d i → (state i j).count ≤ V i) :
    BoundedTask (fun i => d i * a i + V i) (fun i => V i + work i)
      (fun i => .fork (forest (table i) (List.range (d i))) (state i 0))
      (fun i => state i (d i)) := by
  have passes := BoundedTask.indexedPasses d table state (fun i _ => a i) (fun i _ => work i)
    (fun i => V i + work i) step
    (fun i => (hforest i).trans (Nat.le_add_right ..))
    (fun i j h => (hstate i j h).trans (Nat.le_add_right ..))
    (fun i _ _ => Nat.le_add_left ..)
  apply passes.mono _ (fun _ => le_rfl)
  intro i
  have vol := hforest i
  rw [Task.forest_count, List.length_range] at vol
  have sums : (∑ j ∈ Finset.range (d i), (table i j).count) =
      costSum (fun j => (table i j).count) (List.range (d i)) := rfl
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul,
    Nat.mul_one, sums]
  omega

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling a bounded task on the first field of a pair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

/-- Repack the trees on one stack. The only additional live cell is the pair marker. -/
theorem DeckCap.coverFork {cap i : ℕ} {x y : Tree} {r : Deck}
    (h : DeckCap cap (Code.pile i x (Code.pile i y r))) : DeckCap (cap+1) (Code.pile i (.fork x y) r) := by
  intro j
  have hh := h j
  by_cases eq : j = i
  · subst j
    simp only [letters_here, List.length_append, Tree.spell_length, Tree.count] at *
    omega
  · simp only [pile_far i j (Ne.symm eq)] at *
    omega

/-- Transform the first field in place while retaining the second on the same stack.
The spectator contributes its length to space and only constant work to time. -/
theorem BoundedTask.left {I : Type*} {time space : I → ℕ} {input output : I → Tree}
    (h : BoundedTask time space input output) (spectator : I → Tree) :
    BoundedTask time (fun i => space i + (spectator i).count)
      (fun i => .fork (input i) (spectator i)) (fun i => .fork (output i) (spectator i)) := by
  obtain ⟨cmd,C,hc⟩ := h
  refine ⟨splitRoot 0 (fun _ => .pass) (cmd.join (pack 0)), C+8, ?_⟩
  intro i env r base hr
  let subcap := base + (spectator i).count + C * (space i + 1)
  let depth := (C+8)*(space i + (spectator i).count+1)
  let cap := base + depth
  have sub := hc i env (pile 0 (spectator i) r) _ ((show DeckCap base r from hr).pile 0 _)
  change BoundedFits _ _ _ _ _ subcap _ at sub
  have headroom : subcap + 1 ≤ cap := by
    unfold subcap cap depth
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have ret : C * (space i + 1) + 1 ≤ depth := by
    unfold depth
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have first := sub.mono le_rfl (by omega : subcap ≤ cap) le_rfl
  obtain ⟨_,_,run⟩ := sub
  have initial : DeckCap subcap (pile 0 (input i) (pile 0 (spectator i) r)) := run.start
  have finalCap : DeckCap subcap (pile 0 (output i) (pile 0 (spectator i) r)) := run.finish
  have packRun := BoundedFits.pack (output i) (spectator i) r 0 env (depth := depth)
    (finalCap.coverFork.mono headroom)
  have paired := BoundedFits.pair (c := fun _ => .pass) (first.join packRun ret)
    (initial.coverFork.mono headroom) (by omega)
  refine paired.mono ?_ le_rfl le_rfl
  rw [Nat.add_mul]
  omega

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProductRight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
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

/-- Removing the top tree preserves the absolute data cap. -/
theorem DeckCap.unpile {cap i : ℕ} {x : Tree} {r : Deck}
    (h : DeckCap cap (Code.pile i x r)) : DeckCap cap r := by
  intro j
  have hj := h j
  by_cases eq : j = i
  · subst j
    rw [letters_here, List.length_append] at hj
    omega
  · rwa [pile_far _ _ (Ne.symm eq)] at hj

/-- A move has a clock bounded solely by the size of the tree transferred.
The surrounding data remains available on its own registers. -/
theorem BoundedFits.move {i j u base cap depth : ℕ} (hi : i ≠ u) (hj : u ≠ j)
    (x : Tree) (env : Env) (r : Deck) (start : DeckCap base (pile i x r))
    (room : base + 42 * x.count ≤ cap) (ret : 42 * x.count ≤ depth) :
    BoundedFits env (Code.move i j u) (pile i x r) (pile j x r) (42 * x.count) cap depth :=
  BoundedFits.of_fits (fits_move hi hj x env r)
    (fun l => (Nat.add_le_add_right (start l) _).trans room) ret

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProgramForget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering an ordinary P192 task from a space-bounded task

For a fixed command, the compiler's finite register list bounds the part of
the parked deck the command can inspect. Projecting an arbitrary parked deck
to this list supplies the finite initial height required by a bounded task.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space.BoundedTask

open IntegerMultiplication IntegerMultiplication.Code

noncomputable def replaceOutside {A : Type} (active : Finset ℕ) (r frame : Reg A) : Reg A :=
  fun j => if j ∈ active then r j else frame j

theorem replaceOutside_update {A : Type} {active : Finset ℕ} {i : ℕ}
    (hi : i ∈ active) (r frame : Reg A) (v : List A) :
    replaceOutside active (Function.update r i v) frame =
      Function.update (replaceOutside active r frame) i v := by
  funext j
  by_cases h : j = i
  · subst j; simp [replaceOutside, hi]
  · simp [replaceOutside, Function.update_of_ne h]

section
open Prog
variable {A : Type} [Fintype A] (U : List (Loc A))

/-- Arbitrary parked data on registers absent from the finite code have no effect on a run. -/
theorem outsideRun {Γ : Scope A} {c r n s} (run : Prog.Run Γ c r n s)
    (good : Good U Γ c) (above : Above U Γ) (frame : Reg A) :
    Prog.Run Γ c (replaceOutside (used U).toFinset r frame) n
      (replaceOutside (used U).toFinset s frame) := by
  classical
  have touch {G : Scope A} {p : Prog A} (gp : Good U G p) :
      touched p ∈ (used U).toFinset := by
    simp only [used, List.mem_toFinset, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(G, p), gp (sites_self _ _), rfl⟩
  induction run with
  | pass => exact .pass
  | @push Γ i x r =>
    have hi : i ∈ (used U).toFinset := touch good
    rw [replaceOutside_update hi, ← show replaceOutside (used U).toFinset r frame i = r i by
      simp [replaceOutside, hi]]
    exact .push
  | @pop Γ i r =>
    have hi : i ∈ (used U).toFinset := touch good
    rw [replaceOutside_update hi, ← show replaceOutside (used U).toFinset r frame i = r i by
      simp [replaceOutside, hi]]
    exact .pop
  | @look Γ i f r t s child ih =>
    have hi : i ∈ (used U).toFinset := touch good
    apply Prog.Run.look
    rw [show replaceOutside (used U).toFinset r frame i = r i by simp [replaceOutside, hi]]
    apply ih _ above
    intro loc hl
    apply good
    rw [sites]
    simp only [List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨_, mem_options _, hl⟩
  | @join Γ c d r n s m t left right ih jh =>
    refine .join (ih ?_ above) (jh ?_ above)
    · intro loc hl; apply good; rw [sites]; simp [hl]
    · intro loc hl; apply good; rw [sites]; simp [hl]
  | @tie Γ c r n s child ih =>
    have hc : Good U (c :: Γ) c := by intro loc hl; apply good; rw [sites]; simp [hl]
    apply Prog.Run.tie (ih hc ?_)
    intro i a hi
    cases i with
    | zero =>
      have : c = a := by simpa using hi
      subst a; exact hc
    | succ i =>
      simpa using above i a (by simpa using hi)
  | @again Γ i c r n s hi child ih =>
    refine .again hi (ih (above _ _ hi) ?_)
    intro j d hj
    simp only [List.getElem?_drop] at hj
    simpa [List.drop_drop, add_comm] using above _ _ hj

end

end Space.BoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxDensity
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Density of a padded box

If at most `k` axes each lose at most `H` residues from their common padded
width `X`, the fraction of excluded addresses is at most `k * H / X`.
The residual power-of-two axis can be multiplied into the two volumes exactly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

/-- Union bound on the fraction of addresses lost by shortening each axis. The
inequality is cross-multiplied, so it holds for natural cardinalities. -/
theorem box_volume_lower (as : List ℕ) (X H : ℕ)
    (hfit : as.length * H ≤ X) (haxis : ∀ a ∈ as, X - H ≤ a) :
    (X - as.length * H) * X ^ as.length ≤ X * as.prod := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, Nat.add_mul, one_mul] at hfit ⊢
    have hinner : as.length * H ≤ X := by omega
    have ha := haxis a (by simp)
    have hstep : (X - (as.length * H + H)) * X ≤ (X - as.length * H) * a := by
      calc
        _ ≤ (X - as.length * H) * (X - H) := by
          zify [hfit, hinner, show H ≤ X by omega]
          nlinarith [show 0 ≤ (as.length : ℤ) * (H : ℤ) * (H : ℤ) by positivity]
        _ ≤ _ := Nat.mul_le_mul_left _ ha
    calc
      _ = ((X - (as.length * H + H)) * X) * X ^ as.length := by rw [pow_succ]; ring
      _ ≤ ((X - as.length * H) * a) * X ^ as.length := Nat.mul_le_mul_right _ hstep
      _ = ((X - as.length * H) * X ^ as.length) * a := by ring
      _ ≤ (X * as.prod) * a := Nat.mul_le_mul_right _ (ih hinner (fun b hb => haxis b (by simp [hb])))
      _ = X * (a :: as).prod := by simp <;> ring

/-- With at most half the padded volume lost, twice the genuine volume
dominates the padded volume. -/
theorem box_half_occupied (as : List ℕ) (X H k : ℕ) (hX : 0 < X)
    (hlen : as.length ≤ k) (hfit : 2 * k * H ≤ X)
    (haxis : ∀ a ∈ as, X - H ≤ a) : X ^ as.length ≤ 2 * as.prod := by
  have hbound : 2 * (as.length * H) ≤ X := by
    rw [Nat.mul_assoc] at hfit
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right H hlen)).trans hfit
  have h := box_volume_lower as X H (by omega) haxis
  apply Nat.le_of_mul_le_mul_left _ hX
  calc
    _ ≤ (2 * (X - as.length * H)) * X ^ as.length :=
      Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * (X * as.prod) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ = X * (2 * as.prod) := by ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The validity mask in tape order

The box directory lists the fastest axis first. The mask builder traverses the
axes in reverse, making a row of the faster axes for each valid digit and
inserting a row of zeros for each unused digit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxOrder

/-- Local data in traversal order, with the slowest axis at the head.
The two entries are the numbers of valid and unused coordinates. -/
noncomputable def shape (box : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (box.map fun p => (p.2, 2 ^ p.1 - p.2)).reverse

end BoxOrder

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocating address space for synchronized switch stages

A batch contains a bounded number of blocks even when every block has width one. This
leaves enough unused positions for two guarded chunks and an aligned payload. A single
division of the block number computes its batch index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

noncomputable def stageSchedule (batches stages : ℕ) : List (ℕ × ℕ) :=
  (List.range stages).flatMap (fun t => (List.range batches).map (t, ·))

open Benes

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRepair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse tape repair for two chunks with an external control

Each addressed record is a pair of chunks. The control word is read from the current
row's descriptor. The sort compares full destination keys and only transports the
exceptional records, preserving all unmarked records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Strip
open IntegerMultiplication.Code

noncomputable section

variable {X : Type} {r : Regime X} (H L i : X → ℕ)

set_option synthInstance.maxSize 1000

theorem cancelRate {w k n t b : ℕ} (h : w*b ≤ n*t) (u : k*n ≤ w)
    (hw : 0 < w) : k*b ≤ t := by
  apply le_of_mul_le_mul_left (a := w) _ hw
  calc
    w * (k*b) = k * (w*b) := by ring
    _ ≤ k * (n*t) := Nat.mul_le_mul_left _ h
    _ ≤ w*t := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ u

open Dims

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionShort
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed positions in bounded matchings

For an involution on binary address positions, the smaller endpoints enumerate
the transpositions without repetition. Splitting those endpoints in half leaves
enough fixed positions in each factor to hold a short payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {k : ℕ}

/-- One endpoint per nontrivial pair of an involution. -/
noncomputable def lowerEnds (p : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => i < p i

noncomputable def fixedPositions (p : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => p i = i

/-- Count both endpoints of every transposition and each fixed point once. -/
theorem matching_card (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) :
    (fixedPositions p).card + 2 * (lowerEnds p).card = k := by
  let l := lowerEnds p
  let r := l.image p
  have lr : Disjoint l r := by
    rw [Finset.disjoint_left]
    intro x hl hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    have a : y < p y := (Finset.mem_filter.mp hy).2
    have b : p y < p (p y) := (Finset.mem_filter.mp hl).2
    rw [hp] at b
    exact (lt_asymm a b)
  have sep : Disjoint (fixedPositions p) (l ∪ r) := by
    rw [Finset.disjoint_left]
    intro x hfix he
    have e := (Finset.mem_filter.mp hfix).2
    rcases Finset.mem_union.mp he with h | h
    · have a : x < p x := (Finset.mem_filter.mp h).2
      exact (ne_of_lt a) e.symm
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have a : y < p y := (Finset.mem_filter.mp hy).2
      rw [hp] at e
      exact a.ne e
  have total : fixedPositions p ∪ (l ∪ r) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rcases lt_trichotomy x (p x) with e | e | e
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simpa [l, lowerEnds] using e))
    · exact Finset.mem_union_left _ (by simpa [fixedPositions] using e.symm)
    · apply Finset.mem_union_right _ (Finset.mem_union_right _ _)
      exact Finset.mem_image.mpr ⟨p x, by simpa [l, lowerEnds, hp x] using e, hp x⟩
  have count := congrArg Finset.card total
  rw [Finset.card_union_of_disjoint sep, Finset.card_union_of_disjoint lr,
    Finset.card_univ, Fintype.card_fin] at count
  have right : r.card = l.card := Finset.card_image_of_injective _ p.injective
  change (fixedPositions p).card + 2 * l.card = k
  omega

noncomputable def portionFun (p : Equiv.Perm (Fin k)) (s : Finset (Fin k)) (i : Fin k) : Fin k :=
  if min i (p i) ∈ s then p i else i

theorem portion_inv (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (s : Finset (Fin k)) : Function.Involutive (portionFun p s) := by
  intro i
  have hmin : min (p i) (p (p i)) = min i (p i) := by rw [hp, min_comm]
  by_cases h : min i (p i) ∈ s
  · have e : portionFun p s i = p i := ite_eq_left h
    rw [e]
    exact (ite_eq_left (hmin ▸ h)).trans (hp i)
  · have e : portionFun p s i = i := ite_eq_right h
    rw [e, e]

/-- Restrict the involution to pairs whose smaller endpoint lies in the given set. -/
noncomputable def portion (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (s : Finset (Fin k)) : Equiv.Perm (Fin k) :=
  ⟨portionFun p s, portionFun p s, portion_inv p hp s, portion_inv p hp s⟩

theorem portion_apply (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (s : Finset (Fin k)) (i : Fin k) :
    portion p hp s i = if min i (p i) ∈ s then p i else i := rfl

theorem portion_ends (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (s : Finset (Fin k)) : lowerEnds (portion p hp s) = lowerEnds p ∩ s := by
  ext x
  simp only [lowerEnds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  change x < portionFun p s x ↔ x < p x ∧ x ∈ s
  by_cases h : x < p x
  · by_cases hx : x ∈ s <;> simp [portionFun, min_eq_left h.le, h, hx]
  · by_cases hx : min x (p x) ∈ s <;> simp [portionFun, hx, h]

/-- Any prescribed selection of `min(m, ⌈k/4⌉)` lower endpoints,
where `m` is the number of transpositions, yields two small factors. -/
theorem short_portions (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (s : Finset (Fin k)) (hs : s ⊆ lowerEnds p)
    (hlen : s.card = min (lowerEnds p).card ((k+3)/4)) :
    let a := portion p hp s
    let b := portion p hp sᶜ
    a.trans b = p ∧ (∀ i, a i = i ∨ b i = i) ∧
      ∀ q ∈ [a, b], Function.Involutive q ∧
        (lowerEnds q).card ≤ (k+3)/4 ∧ k/2-2 ≤ (fixedPositions q).card := by
  let a := portion p hp s
  let b := portion p hp sᶜ
  have aEnds : lowerEnds a = s := (portion_ends p hp s).trans (Finset.inter_eq_right.mpr hs)
  have bEnds : lowerEnds b = lowerEnds p \ s := by
    rw [portion_ends]
    ext x
    simp
  have ca : (lowerEnds a).card ≤ (k+3)/4 := by rw [aEnds, hlen]; exact min_le_right ..
  have cb : (lowerEnds b).card ≤ (k+3)/4 := by
    rw [bEnds, Finset.card_sdiff_of_subset hs, hlen]
    have htot := matching_card p hp
    omega
  refine ⟨?_,?_,?_⟩
  · apply Equiv.ext
    intro i
    have hmin : min (p i) (p (p i)) = min i (p i) := by rw [hp, min_comm]
    change portionFun p sᶜ (portionFun p s i) = p i
    by_cases h : min i (p i) ∈ s <;> simp [portionFun, h, hmin]
  · intro i
    change portionFun p s i = i ∨ portionFun p sᶜ i = i
    by_cases h : min i (p i) ∈ s <;> simp [portionFun, h]
  · intro q hq
    have h : Function.Involutive q ∧ (lowerEnds q).card ≤ (k+3)/4 := by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact ⟨portion_inv p hp s, ca⟩
      · rcases List.mem_singleton.mp ht with rfl
        exact ⟨portion_inv p hp sᶜ, cb⟩
    have eq := matching_card q h.1
    exact ⟨h.1, h.2, by omega⟩

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledResidues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing a scattered group of cross-chunk XORs

Low destination positions are grouped by residue modulo the guard width. Each group
occupies a single equally spaced guarded pair of chunks. The highest positions are
handled individually. Source selectors are read from an actual list on tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- The leading segment of each P192 chunk is unused. -/
noncomputable def slots (n g r : ℕ) := (n-r)/g-1

/-- A nonsingleton target has room for its segment and the unused leading segment. -/
theorem residue_slot {n g : ℕ} (hg : 0 < g) (j : Fin n) (h : j.val + 2*g ≤ n) :
    j.val / g < slots n g (j.val % g) := by
  have e := Nat.mod_add_div j.val g
  have h₂ : j.val / g + 2 ≤ (n - j.val % g) / g := by
    apply (Nat.le_div_iff_mul_le hg).2
    rw [Nat.add_mul, Nat.mul_comm (j.val / g)]
    omega
  unfold slots
  omega

end Controlled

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

/-- The strict slack in the interchange exponent absorbs every fixed logarithmic
power and multiplicative constant. -/
theorem eventually_logSlack (C : ℝ) (hC : 0 ≤ C) (k : ℕ) {β γ : ℝ} (hβγ : β < γ) :
    ∀ᶠ x : ℝ in atTop, C * (1 + Real.log x) ^ k * x ^ β ≤ x ^ γ := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hβγ)).const_mul_left
    (C * 2 ^ k)).bound zero_lt_one
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with x hx hlog hpos
  simp only [Real.rpow_natCast, Real.norm_eq_abs, one_mul] at hx
  have h₁ : 0 ≤ Real.log x := zero_le_one.trans hlog
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hx
  have h₂ : 1 + Real.log x ≤ 2 * Real.log x := by linarith
  calc
    _ ≤ C * (2 * Real.log x) ^ k * x ^ β := by gcongr
    _ = (C * 2 ^ k * Real.log x ^ k) * x ^ β := by rw [mul_pow, ← mul_assoc]
    _ ≤ x ^ (γ - β) * x ^ β := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hpos.le _)
    _ = x ^ γ := by rw [← Real.rpow_add hpos, sub_add_cancel]

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledSizes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guard width and free bits for a batch of controlled switches -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open Filter

/-- Every fixed multiple of the address logarithm eventually fits in the free slots. -/
theorem eventually_clog_fits (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, d * Nat.clog 2 (k+1) ≤ k := by
  let c := (1 + (Real.log 2)⁻¹)
  have hc : 0 ≤ c := by dsimp [c] <;> positivity
  have tends : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have bound := tends.eventually (eventually_logSlack (2*d*c) (by positivity) 1
    (β := 0) (γ := 1) (by norm_num))
  filter_upwards [bound, eventually_ge_atTop (1:ℕ)] with k hk h₁
  change 2*d*c*(1+Real.log ((k+1 : ℕ) : ℝ))^1 * ((k+1 : ℕ) : ℝ)^(0:ℝ) ≤
    ((k+1 : ℕ) : ℝ)^(1:ℝ) at hk
  simp only [pow_one, Real.rpow_zero, Real.rpow_one, mul_one] at hk
  have hlog := clog_le_logScale (n := k+1) (by omega)
  change (((max 1 (Nat.clog 2 (k+1)) : ℕ) : ℝ)) ≤ c * (1+Real.log ((k+1 : ℕ) : ℝ)) at hlog
  have hc' : ((Nat.clog 2 (k+1) : ℕ) : ℝ) ≤ c * (1+Real.log ((k+1 : ℕ) : ℝ)) :=
    (Nat.cast_le.mpr (Nat.le_max_right ..)).trans hlog
  have hu := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) d)
  push_cast at hk hu
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast h₁
  exact_mod_cast (show (d:ℝ)*(Nat.clog 2 (k+1):ℝ) ≤ k from by nlinarith [hu])

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledTrimmed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Controlled XOR on residue classes within two full-width chunks

Both physical chunks retain the slice beginning at residual offset `r`. The
high unused bits of the first chunk follow the original prefix. Its source
selectors are shifted by that many bits in the little-endian prefix trace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable section

/-- The spectator bits above the slice in each original chunk. -/
noncomputable def trimTop (N r h : ℕ) := N-r-h

theorem trimmedWidth (p N g s r h : ℕ) (fit : r+h ≤ N) :
    (p+trimTop N r h)+h+(r+g+trimTop N r h)+h+(r+s) = p+N+g+N+s := by
  unfold trimTop
  omega

theorem trimmedStart (N g s r h : ℕ) (fit : r+h ≤ N) :
    (r+s)+h+(r+g+trimTop N r h) = s+N+g+r := by
  unfold trimTop
  omega

/-- Embed the original prefix after its newly exposed low spectator bits. -/
noncomputable def trimPort {p : ℕ} (top : ℕ) (j : Fin p) : Fin (p+top) := ⟨j.val+top, by omega⟩

/-- The original prefix begins above both full chunks, the gap and suffix. -/
noncomputable def wholePrefixPort (p N g s : ℕ) (j : Fin p) : Fin (p+N+g+N+s) :=
  ⟨s+N+g+N+j.val, by omega⟩

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionBorrowRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # XOR of rows selected by partial position maps

A pair of inverse read tables describes a matching between two chunks. Three
directed XORs exchange all matched positions at once. Applying three such
exchanges to the smaller endpoints, their partners, and the smaller endpoints
again implements an involution inside one chunk and restores the borrowed row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {B : Type*}

variable [LinearOrder B]

/-- Borrow the position with the same index for each smaller endpoint. -/
noncomputable def borrowIdRead (q : Equiv.Perm B) (i : B) : Option B := if i < q i then some i else none

/-- A borrowed smaller endpoint reads its larger partner in the original row. -/
noncomputable def borrowUpRead (q : Equiv.Perm B) (i : B) : Option B := if i < q i then some (q i) else none

/-- A larger endpoint reads its partner at the borrowed position. -/
noncomputable def borrowDownRead (q : Equiv.Perm B) (i : B) : Option B := if q i < i then some (q i) else none

theorem borrowId_inverse (q : Equiv.Perm B) (i j : B) :
    borrowIdRead q i = some j ↔ borrowIdRead q j = some i := by
  by_cases e : i = j
  · subst j; rfl
  · simp [borrowIdRead, e, Ne.symm e]

theorem borrowPartner_inverse (q : Equiv.Perm B) (hq : Function.Involutive q) (i j : B) :
    borrowDownRead q i = some j ↔ borrowUpRead q j = some i := by
  by_cases e : q i = j
  · subst j
    simp [borrowDownRead, borrowUpRead, hq i]
  · have f : q j ≠ i := fun h => e ((hq j).symm ▸ congrArg q h.symm)
    simp [borrowDownRead, borrowUpRead, e, f]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledCross
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A compiled residue pass between three contiguous chunks

In MSB order the chunks are source, destination and spectator. The bit numbering
inside each chunk is little-endian. Slots in the guarded row are stored in the
opposite order, which is accounted for by the selector on its input tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable section

noncomputable abbrev crossWidth (N : ℕ) := N + N + N

noncomputable def crossPort (N : ℕ) (cj : Fin 3 × Fin N) : Fin (crossWidth N) :=
  ⟨(2-cj.1.val)*N+cj.2.val,by
    obtain ⟨c,j⟩ := cj
    fin_cases c <;> simp [crossWidth] <;> omega⟩

noncomputable def lowRead {N : ℕ} (read : Fin N → Option (Fin N)) (G j : ℕ) :=
  if hj : j < N ∧ j+2*G ≤ N then read ⟨j,hj.1⟩ else none

noncomputable def crossRead {N : ℕ} (read : Fin N → Option (Fin N)) (G r : ℕ)
    (q : Fin (slots N G r)) : Option (Fin N) :=
  lowRead read G (r+q.rev.val*G)

noncomputable def crossControl {N : ℕ} (read : Fin N → Option (Fin N)) (G r n : ℕ) :=
  let b := n-(N+r)
  if h : N+r ≤ n ∧ b/G < slots N G r ∧ b%G = 0 then
    crossRead read G r (⟨b/G,h.2.1⟩ : Fin _).rev
  else none

theorem lowRead_of_slot {N : ℕ} (read : Fin N → Option (Fin N)) (G r n : ℕ)
    (h : N+r ≤ n ∧ (n-(N+r))/G < slots N G r ∧ (n-(N+r))%G=0) :
    crossControl read G r n = lowRead read G (n-N) := by
  have eq := Nat.div_add_mod' (n-(N+r)) G
  rw [h.2.2,Nat.add_zero] at eq
  have e : r+(n-(N+r))/G*G = n-N := by omega
  simp [crossControl,h,crossRead,e]

theorem highControl {N G r : ℕ} (read : Fin N → Option (Fin N)) (n : ℕ)
    (hn : N+N ≤ n) : crossControl read G r n = none := by
  by_cases h : N+r ≤ n ∧ (n-(N+r))/G < slots N G r ∧ (n-(N+r))%G=0
  · rw [lowRead_of_slot read G r n h]
    simp [lowRead,show ¬n-N < N by omega]
  · simp [crossControl,h]

theorem sourcePort {N : ℕ} (q : Fin N) :
    wholePrefixPort N N 0 0 q = crossPort N (0,q) := by
  apply Fin.ext
  simp [wholePrefixPort,crossPort,two_mul]

open IntegerMultiplication.Staff

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatGate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two selected bits of a flat address

The existing two-bit gate expects three natural spectator ranges. Rebracketing
the physical address into five binary fields identifies each spectator with its
ordered ordinal range. These changes of index preserve the encoded tape stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open NearSquareRoot.Space

noncomputable section

noncomputable abbrev GateAddress (p g b : ℕ) := Fin (2^p) × Fin 2 × Fin (2^g) × Fin 2 × Fin (2^b)

noncomputable def changeBits {p g b : ℕ} (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (a : GateAddress p g b) : GateAddress p g b :=
  let z := gate (a.2.1,a.2.2.2.1)
  (a.1,z.1,a.2.2.1,z.2,a.2.2.2.2)

theorem read_two {A : Type} (l m h : List A) (a b a' b' : A) (j : ℕ) :
    (l ++ b' :: (m ++ a' :: h))[j]? =
      if j = l.length then some b' else if j = l.length + 1 + m.length then some a'
      else (l ++ b :: (m ++ a :: h))[j]? := by
  by_cases e : j < l.length
  · simp only [List.getElem?_append_left e]
    split_ifs <;> first | rfl | omega
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  by_cases e₀ : j = l.length
  · simp [e₀]
  have hj : j-l.length = (j-l.length-1)+1 := by omega
  rw [hj,List.getElem?_cons_succ,List.getElem?_cons_succ]
  by_cases em : j-l.length-1 < m.length
  · simp only [List.getElem?_append_left em]
    split_ifs <;> first | rfl | omega
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  by_cases e₁ : j = l.length+1+m.length
  · split_ifs
    rw [show j-l.length-1-m.length=0 by omega]; rfl
  have ht : j-l.length-1-m.length = (j-l.length-1-m.length-1)+1 := by omega
  simp only [e₀,e₁,ite_false, if_false]
  rw [ht,List.getElem?_cons_succ,List.getElem?_cons_succ]

/-- Remaining binary widths when the selected positions are numbered from the
least significant end of the address. -/
noncomputable def gateUpper {k : ℕ} (hi : Fin k) := k-hi.val-1
noncomputable def gateMiddle {k : ℕ} (hi lo : Fin k) := hi.val-lo.val-1

theorem gateWidth {k : ℕ} (hi lo : Fin k) (h : lo < hi) :
    gateUpper hi + 1 + gateMiddle hi lo + 1 + lo.val = k := by
  have hh := hi.isLt
  change lo.val < hi.val at h
  unfold gateUpper gateMiddle
  omega

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering fixed positions at both ends of an address

Only an end position moved by the matching needs to be exchanged. The algorithm
pairs these positions in increasing order with distinct fixed interior positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {k : ℕ}

noncomputable def endPosition (lo hi : ℕ) (x : Fin k) : Bool := decide (x.val < lo ∨ k-hi ≤ x.val)

noncomputable def misplaced (p : Equiv.Perm (Fin k)) (lo hi : ℕ) : List (Fin k) :=
  (List.finRange k).filter (fun x => endPosition lo hi x && decide (p x ≠ x))

noncomputable def available (p : Equiv.Perm (Fin k)) (lo hi : ℕ) : List (Fin k) :=
  (List.finRange k).filter (fun x => !endPosition lo hi x && decide (p x = x))

noncomputable def reserveMoves (p : Equiv.Perm (Fin k)) (lo hi : ℕ) : List (Fin k × Fin k) :=
  (misplaced p lo hi).zip (available p lo hi)

@[simp] theorem mem_misplaced (p : Equiv.Perm (Fin k)) (lo hi : ℕ) (x : Fin k) :
    x ∈ misplaced p lo hi ↔ endPosition lo hi x = true ∧ p x ≠ x := by simp [misplaced]

@[simp] theorem mem_available (p : Equiv.Perm (Fin k)) (lo hi : ℕ) (x : Fin k) :
    x ∈ available p lo hi ↔ endPosition lo hi x = false ∧ p x = x := by simp [available]

noncomputable def endSet (k lo hi : ℕ) : Finset (Fin k) := Finset.univ.filter (fun x => endPosition lo hi x)

theorem endSet_card {lo hi : ℕ} (fit : lo+hi ≤ k) : (endSet k lo hi).card ≤ lo+hi := by
  let left : Fin lo ↪ Fin k := Fin.castLEEmb (by omega)
  let right : Fin hi ↪ Fin k := ⟨fun x => ⟨k-hi+x.val, by have := x.isLt; omega⟩,
    fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have sub : endSet k lo hi ⊆ Finset.univ.map left ∪ Finset.univ.map right := by
    intro x hx
    have he : x.val < lo ∨ k-hi ≤ x.val := by simpa [endSet,endPosition] using hx
    rcases he with hl|hr
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x.val,hl⟩,Finset.mem_univ _,rfl⟩)
    · apply Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
      have := x.isLt
      exact ⟨⟨x.val-(k-hi),by omega⟩, Finset.mem_univ _, Fin.ext (by change k-hi+(x.val-(k-hi)) = x.val; omega)⟩
  simpa using (Finset.card_le_card sub).trans (Finset.card_union_le ..)

theorem badSize (p : Equiv.Perm (Fin k)) (lo hi : ℕ) :
    (misplaced p lo hi).length = ((endSet k lo hi) \ fixedPositions p).card := by
  rw [← List.toFinset_card_of_nodup (show (misplaced p lo hi).Nodup from
    (List.nodup_finRange k).filter _)]
  congr 1
  ext x
  simp [endSet,fixedPositions]

theorem goodSize (p : Equiv.Perm (Fin k)) (lo hi : ℕ) :
    (available p lo hi).length = (fixedPositions p \ (endSet k lo hi)).card := by
  rw [← List.toFinset_card_of_nodup (show (available p lo hi).Nodup from
    (List.nodup_finRange k).filter _)]
  congr 1
  ext x
  simp [endSet,fixedPositions,and_comm]

theorem enough (p : Equiv.Perm (Fin k)) {lo hi : ℕ} (fit : lo+hi ≤ k)
    (free : lo+hi ≤ (fixedPositions p).card) :
    (misplaced p lo hi).length ≤ (available p lo hi).length := by
  rw [badSize,goodSize]
  have hbad := Finset.card_sdiff_add_card_inter (endSet k lo hi) (fixedPositions p)
  have hgood := Finset.card_sdiff_add_card_inter (fixedPositions p) (endSet k lo hi)
  rw [Finset.inter_comm] at hgood
  have h := endSet_card fit
  omega

/-- The number of physical two-position exchanges is bounded by the number of
positions reserved for high row indices plus low payload bits. -/
theorem reserveMoves_length (p : Equiv.Perm (Fin k)) {lo hi : ℕ} (fit : lo+hi ≤ k) :
    (reserveMoves p lo hi).length ≤ lo+hi := by
  apply le_trans (show (reserveMoves p lo hi).length ≤ (misplaced p lo hi).length by simp [reserveMoves])
    ((badSize p lo hi) ▸ (Finset.card_le_card Finset.sdiff_subset).trans (endSet_card fit))

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveMiddle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a matching to the unreserved middle of an address

A permutation which fixes both end intervals acts on the intervening positions.
Its image table is obtained by dropping the low and high rows and subtracting
the low offset from each remaining unary image.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveMiddle
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- The interior positions in little-endian address order. -/
noncomputable def embed (k lo hi : ℕ) : Fin (k - lo - hi) ↪ Fin k where
  toFun j := ⟨lo + j.val, by have := j.isLt; omega⟩
  inj' a b h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

variable {k : ℕ} (q : Equiv.Perm (Fin k)) (lo hi : ℕ)
variable (fix : ∀ x : Fin k, x.val < lo ∨ k - hi ≤ x.val → q x = x)

include fix in
theorem inverse_fixed (x : Fin k) (hx : x.val < lo ∨ k - hi ≤ x.val) : q.symm x = x := by
  apply q.injective
  rw [Equiv.apply_symm_apply, fix x hx]

include fix in
theorem inside (j : Fin (k - lo - hi)) :
    lo ≤ (q ((embed k lo hi) j)).val ∧ (q ((embed k lo hi) j)).val < k - hi := by
  let a := (embed k lo hi) j
  have hj := j.isLt
  have ha : a.val = lo + j.val := rfl
  change lo ≤ (q a).val ∧ (q a).val < k - hi
  by_contra bad
  have he : (q a).val < lo ∨ k - hi ≤ (q a).val := by omega
  have e : q a = a := q.injective (fix _ he)
  rw [e] at he
  omega

noncomputable def localImage (j : Fin (k - lo - hi)) : Fin (k - lo - hi) :=
  ⟨(q (embed k lo hi j)).val - lo, by have := inside q lo hi fix j; omega⟩

theorem embed_image (j : Fin (k - lo - hi)) :
    embed k lo hi (localImage q lo hi fix j) = q (embed k lo hi j) := by
  apply Fin.ext
  change lo + ((q (embed k lo hi j)).val - lo) = _
  have := inside q lo hi fix j
  omega

/-- The canonical action between the low and high reserved bits. -/
noncomputable def middle : Equiv.Perm (Fin (k - lo - hi)) where
  toFun := localImage q lo hi fix
  invFun := localImage q.symm lo hi (inverse_fixed q lo hi fix)
  left_inv j := by
    apply (embed k lo hi).injective
    rw [embed_image, embed_image, Equiv.symm_apply_apply]
  right_inv j := by
    apply (embed k lo hi).injective
    rw [embed_image, embed_image, Equiv.apply_symm_apply]

theorem embed_middle (j : Fin (k - lo - hi)) :
    embed k lo hi (middle q lo hi fix j) = q (embed k lo hi j) :=
  embed_image q lo hi fix j

theorem middle_involutive (inv : Function.Involutive q) :
    Function.Involutive (middle q lo hi fix) := by
  intro j
  apply (embed k lo hi).injective
  rw [embed_middle, embed_middle, inv]

/-- Extend an interior action by the identity at both reserved ends. -/
noncomputable def extend (m : Equiv.Perm (Fin (k - lo - hi))) (x : Fin k) : Fin k :=
  if h : lo ≤ x.val ∧ x.val < k - hi then embed k lo hi (m ⟨x.val - lo, by omega⟩) else x

theorem full_action (x : Fin k) : extend lo hi (middle q lo hi fix) x = q x := by
  unfold extend
  split_ifs with hx
  · rw [embed_middle]
    apply congrArg q
    apply Fin.ext
    change lo + (x.val - lo) = _
    omega
  · exact (fix x (by omega)).symm

end Controlled.ReserveMiddle

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionMirror
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cycle reflections obtained by a finite forward scan

The least position on a permutation orbit is reached within the first `k`
steps. If it is first reached from `x` in `t` steps, applying `t` more
steps gives the reflection of `x` about that least position.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {k : ℕ} (p : Equiv.Perm (Fin k))

noncomputable def orbitWindow (x : Fin k) : Finset (Fin k) :=
  Finset.univ.image fun j : Fin (k+1) => (p^j.val) x

theorem window_nonempty (x : Fin k) : (orbitWindow p x).Nonempty :=
  ⟨x, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

/-- Minimum seen on the bounded forward traversal of the orbit of `x`. -/
noncomputable def orbitMin (x : Fin k) : Fin k := (orbitWindow p x).min' (window_nonempty p x)

theorem min_in_window (x : Fin k) : orbitMin p x ∈ orbitWindow p x :=
  Finset.min'_mem _ _

theorem orbitMin_le_power (x : Fin k) (j : Fin (k+1)) : orbitMin p x ≤ (p^j.val) x :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem orbitMin_hit (x : Fin k) : ∃ j ≤ k, (p^j) x = orbitMin p x := by
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp (min_in_window p x)
  exact ⟨j.val, Nat.le_of_lt_succ j.isLt, e⟩

noncomputable def hits (x : Fin k) : Finset (Fin (k+1)) :=
  Finset.univ.filter fun j => (p^j.val) x = orbitMin p x

theorem hits_nonempty (x : Fin k) : (hits p x).Nonempty := by
  obtain ⟨j,h,e⟩ := orbitMin_hit p x
  exact ⟨⟨j,Nat.lt_succ_of_le h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩

/-- First step at which the least orbit position occurs. -/
noncomputable def orbitTime (x : Fin k) : Fin (k+1) := (hits p x).min' (hits_nonempty p x)

theorem orbitTime_spec (x : Fin k) : (p^(orbitTime p x).val) x = orbitMin p x :=
  (Finset.mem_filter.mp (Finset.min'_mem (hits p x) (hits_nonempty p x))).2

theorem mem_window {x y : Fin k} : y ∈ orbitWindow p x ↔ p.SameCycle x y := by
  classical
  constructor
  · rintro hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  · intro h
    let orbit := Finset.univ.filter (p.SameCycle x)
    have mem (z : Fin k) : z ∈ orbit ↔ p.SameCycle x z := by simp [orbit]
    have cyc : p.IsCycleOn (orbit : Set (Fin k)) := by
      refine ⟨p.bijOn (fun z => ?_), fun a ha b hb => ((mem a).mp ha).symm.trans ((mem b).mp hb)⟩
      change p z ∈ orbit ↔ z ∈ orbit
      rw [mem,mem,Equiv.Perm.sameCycle_apply_right]
    obtain ⟨j,hj,hit⟩ := cyc.exists_pow_eq ((mem x).mpr Equiv.Perm.SameCycle.rfl) ((mem y).mpr h)
    have bounded : orbit.card ≤ k := (Finset.card_le_univ orbit).trans_eq (Fintype.card_fin k)
    exact Finset.mem_image.mpr ⟨⟨j,by omega⟩,Finset.mem_univ _,hit⟩

theorem orbitMin_eq {x y : Fin k} (h : p.SameCycle x y) : orbitMin p x = orbitMin p y := by
  have eq : orbitWindow p x = orbitWindow p y := by
    ext z
    rw [mem_window,mem_window]
    exact ⟨h.symm.trans, h.trans⟩
  unfold orbitMin
  congr 1

/-- Reflect about the canonical minimum using only positive powers of the input table. -/
noncomputable def forwardMirror (x : Fin k) : Fin k := (p^(orbitTime p x).val) (orbitMin p x)

/-- Any visit time to the minimum gives the same reflected position. -/
theorem forwardMirror_of_power (x : Fin k) (j : ℕ) (h : (p^j) x = orbitMin p x) :
    forwardMirror p x = (p^j) (orbitMin p x) := by
  change (p^(orbitTime p x).val) _ = _
  conv_lhs => rw [← h]
  conv_rhs => rw [← orbitTime_spec p x]
  simpa only [zpow_natCast] using p.zpow_apply_comm (orbitTime p x).val (j : ℤ) (x := x)

theorem join_exponents (j t : ℤ) (x : Fin k) : (p^j) ((p^t) x) = (p^(j+t)) x := by
  rw [zpow_add]
  rfl

theorem mirror_at_power (x : Fin k) (j : ℤ) :
    forwardMirror p ((p^j) (orbitMin p x)) = (p^(-j)) (orbitMin p x) := by
  let b := orbitMin p x
  let y := (p^j) b
  have same : p.SameCycle x y := Equiv.Perm.sameCycle_zpow_right.mpr ((mem_window p).mp (min_in_window p x))
  have base : orbitMin p y = b := (orbitMin_eq p same).symm
  have hit := orbitTime_spec p y
  rw [base] at hit
  change (p^(orbitTime p y).val) (orbitMin p y) = (p^(-j)) b
  rw [base]
  apply (p^j).injective
  rw [join_exponents, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
  rw [← zpow_natCast, p.zpow_apply_comm j (orbitTime p y).val]
  exact hit

theorem return_to_start (x : Fin k) :
    (p^(-(orbitTime p x).val : ℤ)) (orbitMin p x) = x := by
  rw [← orbitTime_spec p x, ← zpow_natCast, join_exponents, neg_add_cancel, zpow_zero]
  rfl

theorem forwardMirror_involutive : Function.Involutive (forwardMirror p) := by
  intro x
  have e : forwardMirror p x = (p^((orbitTime p x).val : ℤ)) (orbitMin p x) := by
    simp only [forwardMirror, zpow_natCast]
  rw [e, mirror_at_power, return_to_start]

theorem shiftedMirror_involutive : Function.Involutive (p ∘ forwardMirror p) := by
  intro x
  simp only [Function.comp_apply]
  let j : ℤ := (orbitTime p x).val
  have shift (n : ℤ) (b : Fin k) : p ((p^n) b) = (p^(1+n)) b := by
    rw [← join_exponents, zpow_one]
  have e : p (forwardMirror p x) = (p^(1+j)) (orbitMin p x) := by
    rw [← shift]
    simp only [forwardMirror, j, zpow_natCast]
  rw [e, mirror_at_power, shift, show 1 + -(1+j) = -j by omega, return_to_start]

/-- The canonical reflections can be composed to implement the input permutation. -/
theorem forwardMirror_factor :
    let a : Equiv.Perm (Fin k) := ⟨forwardMirror p, forwardMirror p,
      forwardMirror_involutive p, forwardMirror_involutive p⟩
    let b : Equiv.Perm (Fin k) := ⟨p ∘ forwardMirror p, p ∘ forwardMirror p,
      shiftedMirror_involutive p, shiftedMirror_involutive p⟩
    a.trans b = p := by
  apply Equiv.ext
  intro x
  exact congrArg p (forwardMirror_involutive p x)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionDescriptorEval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the executable bit-position reflection tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Reflections

open IntegerMultiplication.Code

variable {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Fin k)

/-- The two permutations whose actual lookup tables the program returns. -/
noncomputable def first : Equiv.Perm (Fin k) :=
  ⟨forwardMirror p,forwardMirror p,forwardMirror_involutive p,forwardMirror_involutive p⟩

noncomputable def second : Equiv.Perm (Fin k) :=
  ⟨p ∘ forwardMirror p,p ∘ forwardMirror p,shiftedMirror_involutive p,shiftedMirror_involutive p⟩

theorem factor : (first p).trans (second p) = p := forwardMirror_factor p

end Controlled.Reflections

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveShort
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical short matching factors

The first factor uses the first `⌈k/4⌉` lower endpoints in address order.
The second factor uses the remaining transpositions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveShort

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {k : ℕ}

/-- Lower endpoints in increasing physical bit-position order. -/
noncomputable def lowerList (p : Equiv.Perm (Fin k)) : List (Fin k) :=
  (List.finRange k).filter (fun j => decide (j < p j))

/-- Endpoints assigned to the first matching. -/
noncomputable def firstEnds (p : Equiv.Perm (Fin k)) :=
  ((lowerList p).take ((k+3)/4)).toFinset

theorem lowerList_toFinset (p : Equiv.Perm (Fin k)) : (lowerList p).toFinset = lowerEnds p := by
  ext j
  simp [lowerList, lowerEnds]

theorem lowerList_nodup (p : Equiv.Perm (Fin k)) : (lowerList p).Nodup :=
  (List.nodup_finRange _).filter _

theorem firstEnds_subset (p : Equiv.Perm (Fin k)) : firstEnds p ⊆ lowerEnds p := by
  rw [← lowerList_toFinset]
  intro j h
  apply List.mem_toFinset.mpr
  exact List.mem_of_mem_take (List.mem_toFinset.mp h)

theorem firstEnds_card (p : Equiv.Perm (Fin k)) :
    (firstEnds p).card = min (lowerEnds p).card ((k+3)/4) := by
  rw [firstEnds, List.toFinset_card_of_nodup ((lowerList_nodup p).take), List.length_take,
    ← lowerList_toFinset, List.toFinset_card_of_nodup (lowerList_nodup p), min_comm]

noncomputable def first (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) := portion p hp (firstEnds p)

noncomputable def second (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) := portion p hp (firstEnds p)ᶜ

theorem short_bounds (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) :
    (first p hp).trans (second p hp) = p ∧
      (∀ i, first p hp i = i ∨ second p hp i = i) ∧
      ∀ q ∈ [first p hp, second p hp], Function.Involutive q ∧
        (lowerEnds q).card ≤ (k+3)/4 ∧ k/2-2 ≤ (fixedPositions q).card :=
  short_portions p hp _ (firstEnds_subset p) (firstEnds_card p)

/-- Two ordered short factors for each of the two executable cycle reflections. -/
noncomputable def four (p : Equiv.Perm (Fin k)) : List (Equiv.Perm (Fin k)) :=
  let a := Reflections.first p
  let b := Reflections.second p
  [first a (forwardMirror_involutive p), second a (forwardMirror_involutive p),
    first b (shiftedMirror_involutive p), second b (shiftedMirror_involutive p)]

theorem four_factor (p : Equiv.Perm (Fin k)) :
    (four p).foldr Equiv.trans (Equiv.refl _) = p := by
  let a := Reflections.first p
  let b := Reflections.second p
  have ha := (short_bounds a (forwardMirror_involutive p)).1
  have hb := (short_bounds b (shiftedMirror_involutive p)).1
  exact (congrArg₂ Equiv.trans ha hb).trans (Reflections.factor p)

theorem four_short (p q : Equiv.Perm (Fin k)) (hq : q ∈ four p) :
    Function.Involutive q ∧ (lowerEnds q).card ≤ (k+3)/4 ∧ k/2-2 ≤ (fixedPositions q).card := by
  let a := Reflections.first p
  let b := Reflections.second p
  have ha := (short_bounds a (forwardMirror_involutive p)).2.2
  have hb := (short_bounds b (shiftedMirror_involutive p)).2.2
  change q ∈ [first a _, second a _] ++ [first b _, second b _] at hq
  exact (List.mem_append.mp hq).elim (ha q) (hb q)

open Filter

end Controlled.ReserveShort

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four position matchings with reserved high and low address bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {k lo hi : ℕ}

theorem reserveMoves_distinct (p : Equiv.Perm (Fin k)) (lo hi : ℕ) (e : Fin k × Fin k)
    (h : e ∈ reserveMoves p lo hi) : e.1 ≠ e.2 := by
  obtain ⟨a,b⟩ := List.of_mem_zip h
  exact fun same => ((mem_misplaced p lo hi _).mp a).2
    (same.symm ▸ ((mem_available p lo hi _).mp b).2)

/-- Data used by one physical stage: first relocate, then act on the interior,
then undo the relocation. Both end widths remain explicit. -/
structure ReserveStage (k lo hi : ℕ) where
  moves : List (Fin k × Fin k)
  inner : Equiv.Perm (Fin (k-lo-hi))

namespace ReserveStage

theorem fold_apply (l : List (Equiv.Perm (Fin k))) (x : Fin k) :
    l.foldl (fun y e => e y) x = l.foldr Equiv.trans (Equiv.refl _) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact ih (a x)

end ReserveStage
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionChunkView
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native chunk positions and the binary prefix view -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication.Adic IntegerMultiplication.Strip

theorem chunkFactor (k : ℕ) : k%3 + crossWidth (k/3) = k := by unfold crossWidth; omega

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveTile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing a middle-address permutation between two fixed fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveTile
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip

variable {k lo hi : ℕ} (fit : lo + hi ≤ k)

/-- The physical address of a bit in the low field. -/
noncomputable abbrev lowPort (j : Fin lo) : Fin k := ⟨j.val, by have := j.isLt; omega⟩

/-- The physical address of a bit in the high field. -/
noncomputable abbrev highPort (j : Fin hi) : Fin k := ⟨(k - lo - hi + lo) + j.val,
  by have := j.isLt; omega⟩

end Controlled.ReserveTile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReservePack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the low address suffix into each middle record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReservePack
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code IntegerMultiplication.Strip

variable {X Z : Type} [Codec Z] {S T U : X → Type}
variable (v : (x : X) → S x × T x → U x → Z)

variable {w : X → ℝ} {src : X → Tree}

variable (n B : X → ℕ)

/-- The row program sees one record per middle address. -/
noncomputable abbrev records (n : X → ℕ) (x : X) := 2 ^ n x

/-- The computational payload width includes all low addresses. -/
noncomputable abbrev packed (B m : X → ℕ) (x : X) := 2 ^ B x * m x

theorem bounds {a b M V : ℕ} (ha : 0 < a) (hm : 0 < M) (hb : b ≤ M)
    (vol : a * M ≤ V) : (a + 1) * (b + 1) ≤ 4 * V := by
  calc
    _ ≤ (2 * a) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (a * M) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ vol

end Controlled.ReservePack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionWalshWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Widths in the fixed-point Walsh execution

Once the number of array operations and the gains from individual arrays have
polynomial bounds, their contribution to the required word width is absorbed
by a fixed number of bits per address bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter

section

/-- A common envelope for operation counts and gains is eventually below the
array length. -/
theorem eventually_polynomial_le_array_length (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * (1 + (k : ℝ))^d ≤ (2 : ℝ)^k := by
  have h₀ := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (by norm_num : 1 < (2 : ℝ))
  have h := (h₀.const_mul_left (C * 2^d)).bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop 1] with k hk hk₁
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk₁
  calc
    C * (1 + (k : ℝ))^d ≤ C * (2 * (k : ℝ))^d := by gcongr; linarith
    _ = (C * 2^d) * (k : ℝ)^d := by ring
    _ ≤ (2 : ℝ)^k := by simpa [Real.norm_eq_abs, abs_of_nonneg, hC] using hk

/-- Include the finite initial range when absorbing a polynomial setup clock
into the length of a binary array. -/
theorem polynomial_le_multiple_array_length (d : ℕ) :
    ∃ C : ℕ, ∀ k : ℕ, (k+1)^d ≤ C*2^k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_polynomial_le_array_length 1 (by norm_num) d)
  refine ⟨(K+1)^d, fun k => ?_⟩
  by_cases hk : K ≤ k
  · have h := hK k hk
    simp only [one_mul, add_comm (1 : ℝ)] at h
    exact (show (k+1)^d ≤ (2 : ℕ)^k by exact_mod_cast h).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · have h : (k+1)^d ≤ (K+1)^d := Nat.pow_le_pow_left (by omega) _
    exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveSmall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Position exchanges for a permutation of bounded width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveSmall

open IntegerMultiplication IntegerMultiplication.Code

variable {k : ℕ}

/-- One exchange for each transposition, in increasing order of its smaller endpoint. -/
noncomputable def moves (p : Equiv.Perm (Fin k)) : List (Fin k × Fin k) :=
  (ReserveShort.lowerList p).map (fun j => (j, p j))

theorem moves_length (p : Equiv.Perm (Fin k)) : (moves p).length ≤ k := by
  simpa [moves, ReserveShort.lowerList] using
    (List.length_filter_le (fun j : Fin k => decide (j < p j)) (List.finRange k))

theorem moves_distinct (p : Equiv.Perm (Fin k)) :
    ∀ z ∈ moves p, z.1 ≠ z.2 := by
  rintro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  exact ne_of_lt (of_decide_eq_true (List.mem_filter.mp hj).2 : j < p j)

/-- The last exchange in the list acts first in the position permutation. -/
noncomputable def fullMoves (p : Equiv.Perm (Fin k)) :=
  moves (Reflections.second p) ++ moves (Reflections.first p)

theorem fullMoves_length (p : Equiv.Perm (Fin k)) : (fullMoves p).length ≤ 2*k := by
  rw [fullMoves, List.length_append, two_mul]
  exact Nat.add_le_add (moves_length _) (moves_length _)

theorem fullMoves_distinct (p : Equiv.Perm (Fin k)) : ∀ z ∈ fullMoves p, z.1 ≠ z.2 := by
  intro z hz
  exact (List.mem_append.mp hz).elim (moves_distinct _ z) (moves_distinct _ z)

end Controlled.ReserveSmall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledThree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing source, target and auxiliary among three equal chunks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Adic IntegerMultiplication.Packed
open IntegerMultiplication.Code

inductive ChunkSwap where
  | leftMiddle | leftRight | middleRight
deriving DecidableEq, Inhabited

namespace ChunkSwap

noncomputable def front : ChunkSwap → ℕ → ℕ
  | .middleRight, n => n
  | _, _ => 0

noncomputable def gap : ChunkSwap → ℕ → ℕ
  | .leftRight, n => n
  | _, _ => 0

noncomputable def back : ChunkSwap → ℕ → ℕ
  | .leftMiddle, n => n
  | _, _ => 0

noncomputable def apply {A : Type} : ChunkSwap → A × A × A → A × A × A
  | .leftMiddle, (a,b,c) => (b,a,c)
  | .leftRight, (a,b,c) => (c,b,a)
  | .middleRight, (a,b,c) => (a,c,b)

end ChunkSwap
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionLayerTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the bit-position XOR descriptors from a permutation table

The input contains a width, the starts of the two chunks, and one unary image for
each address position. A row in the output is either the local index of its partner
in the source chunk or an empty entry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Code

/-- Embed a local position in the given contiguous chunk. -/
noncomputable def chunkAt {k s m : ℕ} (hs : s+m ≤ k) (j : Fin m) : Fin k := ⟨s+j.val,by omega⟩

noncomputable def localValue {k m s : ℕ} (hs : s+m ≤ k) (v : Equiv.Perm (Fin k)) (i : Fin m) : Fin m :=
  let y := v (chunkAt hs i)
  if h : s ≤ y.val ∧ y.val < s+m then ⟨y.val - s, by omega⟩ else i

theorem localValue_inv {k m s : ℕ} (hs : s+m ≤ k) (v : Equiv.Perm (Fin k))
    (hv : Function.Involutive v) : Function.Involutive (localValue hs v) := by
  intro i
  let y := v (chunkAt hs i)
  by_cases h : s ≤ y.val ∧ y.val < s+m
  · have hin : s ≤ (chunkAt hs i).val ∧ (chunkAt hs i).val < s+m :=
      ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩
    let j : Fin m := ⟨y.val-s,by omega⟩
    have ej : localValue hs v i = j := dite_eq_left h
    have ej' : chunkAt hs j = y := Fin.ext (show s+(y.val-s) = y.val by omega)
    rw [ej]
    simp only [localValue, ej', y, hv (chunkAt hs i), dite_eq_left hin]
    exact Fin.ext (show s+i.val-s = i.val by omega)
  · have e : localValue hs v i = i := dite_eq_right h
    rw [e,e]

/-- Restrict the involution to the transpositions entirely inside this chunk. -/
noncomputable def withinChunk {k m s : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (hs : s+m ≤ k) : Equiv.Perm (Fin m) :=
  ⟨localValue hs v,localValue hs v,localValue_inv hs v hv,localValue_inv hs v hv⟩

theorem withinChunk_involutive {k m s : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (hs : s+m ≤ k) : Function.Involutive (withinChunk v hv hs) := localValue_inv hs v hv

theorem chunkFits (k : ℕ) (c : Fin 3) : k/3*c.val + k/3 ≤ k := by
  have h := Nat.mul_le_mul_left (k/3) (show c.val+1 ≤ 3 by omega)
  rw [Nat.mul_succ] at h
  omega

/-- The chunk-restricted involution read from a native table. -/
noncomputable def nativeWithin {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v) (c : Fin 3) :=
  withinChunk v hv (chunkFits k c)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFixedSchedule
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed schedule for the six unordered pairs of three chunks

The endpoints of a transposition can be tagged by any assignment to three
chunks. Exactly one of the six stages owns the unordered pair of tags, including
when the endpoints lie in the same chunk.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.FixedSchedule

variable {α : Type*} (u : Equiv.Perm α) (hu : Function.Involutive u) (tag : α → Fin 3)

noncomputable def pairs : List (Fin 3 × Fin 3) := [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

noncomputable def test (c d : Fin 3) (x : α) : Prop :=
  (tag x = c ∧ tag (u x) = d) ∨ (tag x = d ∧ tag (u x) = c)

noncomputable instance instDecidableTest (c d : Fin 3) (x : α) : Decidable (test u tag c d x) := by
  unfold test
  infer_instance

noncomputable def select (c d : Fin 3) (x : α) : α := if test u tag c d x then u x else x

include hu
theorem stable (c d : Fin 3) (x : α) : test u tag c d (u x) ↔ test u tag c d x := by
  unfold test
  rw [hu x]
  tauto

theorem select_involutive (c d : Fin 3) : Function.Involutive (select u tag c d) := by
  intro x
  by_cases t : test u tag c d x <;> simp [select,t,stable u hu tag,hu x]

/-- Restriction of an involution to the transpositions with the indicated pair
of chunk endpoints. Either orientation of the two chunks is accepted. -/
noncomputable def restrict (c d : Fin 3) : Equiv.Perm α :=
  ⟨select u tag c d,select u tag c d,select_involutive u hu tag c d,select_involutive u hu tag c d⟩

theorem restrict_apply (c d : Fin 3) (x : α) :
    restrict u hu tag c d x = if (tag x = c ∧ tag (u x) = d) ∨ (tag x = d ∧ tag (u x) = c)
      then u x else x := rfl

theorem restrict_involutive (c d : Fin 3) : Function.Involutive (restrict u hu tag c d) :=
  select_involutive u hu tag c d

/-- The fixed six-pair schedule realizes the original involution. -/
theorem run (x : α) :
    pairs.foldl (fun y q => restrict u hu tag q.1 q.2 y) x = u x := by
  have action (a b : Fin 3) (ha : tag x = a) (hb : tag (u x) = b) :
      pairs.foldl (fun y q => restrict u hu tag q.1 q.2 y) x = u x := by
    fin_cases a <;> fin_cases b <;> simp [pairs,restrict_apply,hu x,ha,hb]
  exact action _ _ rfl rfl

/-- Applying the six chunk-pair programs in the listed order transforms
every stored word by pullback along the original position permutation. -/
theorem word_action {V : Type*} (w : α → V) :
    pairs.foldl (fun word q => word ∘ restrict u hu tag q.1 q.2) w = w ∘ u := by
  have forward (l : List (Fin 3 × Fin 3)) (v : α → V) (x : α) :
      l.foldl (fun word q => word ∘ restrict u hu tag q.1 q.2) v
        (l.foldl (fun y q => restrict u hu tag q.1 q.2 y) x) = v x := by
    induction l generalizing x v with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons,ih,Function.comp_apply,restrict_involutive u hu tag a.1 a.2 x]
  funext x
  have action := forward pairs w (u x)
  rw [run,hu x] at action
  exact action

end Controlled.FixedSchedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramGather
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving the two named chunk rows to the physical instruction positions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication.Code

noncomputable def layout : List (Fin 3 × Fin 3) → Equiv.Perm (Fin 3)
  | [] => Equiv.refl _
  | a :: t => (layout t).trans (Equiv.swap a.1 a.2)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestLocal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Integer value of the per-record mass with a polynomial allowance for the
header at exponent `k`. -/
noncomputable def massNat (r : Regime I) (n l : I → ℕ) (k : ℕ) (i : I) :=
  n i * (l i + (r.scale i+1)^k)

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeIncidence
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incidence counts for products of directed rectangles

A rectangle chooses a set of active coordinates, then a local key at each
coordinate. For a fixed endpoint, incidence factorizes coordinate by coordinate.
The innermost nontrivial coordinate can have a different incidence cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Rectangles

open scoped Classical

variable {ι J : Type*} [Fintype ι] [Fintype J]

theorem sum_le_choose_mul {p C : ℕ} (g : {s : Finset ι // s.card = p} → ℕ)
    (h : ∀ s, g s ≤ C) :
    ∑ s, g s ≤ (Fintype.card ι).choose p * C := by
  simpa [Fintype.card_finset_len] using
    (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h s)

/-- Count keys given on the active coordinates only. The values off the active
coordinates are stored in the rectangle, and an endpoint determines them uniquely. -/
theorem card_incident_active_complement (p : ℕ) (K A : Type*) [Fintype K] [Fintype A]
    (I : ι → K → Prop) (x : ι → A) {B : ℕ}
    (h : ∀ i, Fintype.card {r : K // I i r} ≤ B) :
    Fintype.card {r : (s : {s : Finset ι // s.card = p}) ×
        ((s.val → K) × ({i : ι // i ∉ s.val} → A)) //
        (∀ i : r.1.val, I i (r.2.1 i)) ∧ ∀ i : {i : ι // i ∉ r.1.val}, r.2.2 i = x i} ≤
      (Fintype.card ι).choose p * B ^ p := by
  let e : {r : (s : {s : Finset ι // s.card = p}) ×
      ((s.val → K) × ({i : ι // i ∉ s.val} → A)) //
      (∀ i : r.1.val, I i (r.2.1 i)) ∧ ∀ i : {i : ι // i ∉ r.1.val}, r.2.2 i = x i} ≃
      (s : {s : Finset ι // s.card = p}) × ((i : s.val) → {r : K // I i r}) :=
    { toFun := fun ⟨⟨s, f, _⟩, hf, _⟩ => ⟨s, fun i => ⟨f i, hf i⟩⟩
      invFun := fun ⟨s, f⟩ => ⟨⟨s, fun i : s.val => (f i).val, fun i : {i : ι // i ∉ s.val} => x i⟩,
        fun i => (f i).property, fun _ => rfl⟩
      left_inv := by
        rintro ⟨⟨s, f, g⟩, hf, hg⟩
        obtain rfl : g = fun i : {i : ι // i ∉ s.val} => x i := funext hg
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply sum_le_choose_mul
  intro s
  rw [Fintype.card_pi]
  calc
    ∏ i : s.val, Fintype.card {r : K // I i r} ≤ ∏ _i : s.val, B :=
      Finset.prod_le_prod' fun i _ => h i
    _ = B ^ p := by simp [s.property]


/-- The anchor stores both endpoint letters. One is fixed by the incident word,
so the anchor contributes at most a single factor of the alphabet size. -/
theorem card_incident_anchor_complement [DecidableEq ι] (p : ℕ) (K A : Type*) [Fintype K]
    [Fintype A] (a : (s : {s : Finset ι // s.card = p}) → s.val)
    (side : Bool) (I : ι → K → Prop) (x : ι → A) {B : ℕ}
    (h : ∀ i, Fintype.card {r : K // I i r} ≤ B) :
    Fintype.card {r : (s : {s : Finset ι // s.card = p}) ×
      ((A × A) × ((s.val.erase (a s) → K) × ({i : ι // i ∉ s.val} → A))) //
      r.2.1.1 ≠ r.2.1.2 ∧ (if side then r.2.1.2 else r.2.1.1) = x (a r.1) ∧
      (∀ i : r.1.val.erase (a r.1), I i (r.2.2.1 i)) ∧
      ∀ i : {i : ι // i ∉ r.1.val}, r.2.2.2 i = x i} ≤
      (Fintype.card ι).choose p * (Fintype.card A * B ^ (p - 1)) := by
  let Raw := (s : {s : Finset ι // s.card = p}) ×
    ((A × A) × ((s.val.erase (a s) → K) × ({i : ι // i ∉ s.val} → A)))
  let Packed := (s : {s : Finset ι // s.card = p}) ×
    (A × ((i : s.val.erase (a s)) → {r : K // I i r}))
  let decode : Packed → Raw := fun ⟨s, b, f⟩ => ⟨s,
    (if side then (b, x (a s)) else (x (a s), b)),
    fun i => (f i).val, fun i : {i : ι // i ∉ s.val} => x i⟩
  trans Fintype.card Packed
  · apply Fintype.card_le_of_injective
      (fun r => (⟨r.val.1, if side then r.val.2.1.1 else r.val.2.1.2,
        fun i => ⟨r.val.2.2.1 i, r.property.2.2.1 i⟩⟩ : Packed))
    intro u v e
    have recover (r : Raw) (hr : ∀ i : {i : ι // i ∉ r.1.val}, r.2.2.2 i = x i)
        (ha : (if side then r.2.1.2 else r.2.1.1) = x (a r.1))
        (hk : ∀ i : r.1.val.erase (a r.1), I i (r.2.2.1 i)) :
        decode ⟨r.1, if side then r.2.1.1 else r.2.1.2,
          fun i => ⟨r.2.2.1 i, hk i⟩⟩ = r := by
      rcases r with ⟨s, ⟨b,c⟩, f, g⟩
      obtain rfl : g = fun i : {i : ι // i ∉ s.val} => x i := funext hr
      cases side <;> simp_all [decode]
    exact Subtype.ext <| (recover u.val u.property.2.2.2 u.property.2.1 u.property.2.2.1).symm.trans
      ((congrArg decode e).trans (recover v.val v.property.2.2.2 v.property.2.1 v.property.2.2.1))
  · dsimp [Packed]
    rw [Fintype.card_sigma]
    apply sum_le_choose_mul
    intro s
    rw [Fintype.card_prod, Fintype.card_pi]
    apply Nat.mul_le_mul_left
    calc
      ∏ i : s.val.erase (a s), Fintype.card {r : K // I i r} ≤
          ∏ _i : s.val.erase (a s), B := Finset.prod_le_prod' fun i _ => h i
      _ = B ^ (p - 1) := by simp [Finset.card_erase_of_mem (a s).property, s.property]

end Rectangles

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFarOuter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Products of directed rectangles on the outer labels

An outer key specifies the changing coordinates, one inner rectangle on each of
those coordinates, and a common inner word on every other coordinate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OuterRectangles

variable {ι A K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

noncomputable abbrev Key (ι A K : Type*) [DecidableEq ι] (p : ℕ) :=
  (s : {s : Finset ι // s.card = p}) × ((↑s.val → K) × ({i // i ∉ s.val} → A))

noncomputable def Incident (I : Bool → K → A → Prop) {p : ℕ} (side : Bool) (r : Key ι A K p)
    (x : ι → A) : Prop :=
  (∀ i, I side (r.2.1 i) (x i)) ∧ ∀ i, r.2.2 i = x i

noncomputable def differing (x y : ι → A) : Finset ι := Finset.univ.filter fun i => x i ≠ y i

omit [DecidableEq ι] in
@[simp] theorem mem_differing {x y : ι → A} {i : ι} :
    i ∈ differing x y ↔ x i ≠ y i := by simp [differing]

noncomputable def Supported (far : A → A → Prop) (p : ℕ) (x y : ι → A) : Prop :=
  (differing x y).card = p ∧ ∀ i, x i ≠ y i → far (x i) (y i)

variable {I : Bool → K → A → Prop} {far : A → A → Prop} {p : ℕ}

theorem active_eq_differing
    (irrefl : ∀ a, ¬ far a a)
    (cross : ∀ {k x y}, I false k x → I true k y → far x y)
    {r : Key ι A K p} {x y : ι → A} (hx : Incident I false r x)
    (hy : Incident I true r y) : r.1.val = differing x y := by
  ext i
  rw [mem_differing]
  constructor
  · intro hi he
    have hf := cross (hx.1 ⟨i, hi⟩) (hy.1 ⟨i, hi⟩)
    change far (x i) (y i) at hf
    exact irrefl _ (he ▸ hf)
  · contrapose!
    intro hi
    exact (hx.2 ⟨i, hi⟩).symm.trans (hy.2 ⟨i, hi⟩)

/-- Crossing a rectangle yields an off-diagonal supported pair whenever `p > 0`. -/
theorem supported_of_incident
    (irrefl : ∀ a, ¬ far a a)
    (cross : ∀ {k x y}, I false k x → I true k y → far x y)
    {r : Key ι A K p} {x y : ι → A} (hx : Incident I false r x)
    (hy : Incident I true r y) : Supported far p x y := by
  have he := active_eq_differing irrefl cross hx hy
  refine ⟨he ▸ r.1.property, fun i hi => ?_⟩
  have hr : i ∈ r.1.val := he ▸ mem_differing.mpr hi
  exact cross (hx.1 ⟨i, hr⟩) (hy.1 ⟨i, hr⟩)

/-- The outer off-diagonal support is a disjoint union of product rectangles. -/
theorem supported_iff_unique
    (irrefl : ∀ a, ¬ far a a)
    (cross : ∀ {k x y}, I false k x → I true k y → far x y)
    (cover : ∀ x y, far x y → ∃! k, I false k x ∧ I true k y)
    (x y : ι → A) :
    Supported far p x y ↔ ∃! r : Key ι A K p, Incident I false r x ∧ Incident I true r y := by
  classical
  constructor
  · rintro ⟨hcard, hfar⟩
    let S : {s : Finset ι // s.card = p} := ⟨differing x y, hcard⟩
    have unique (i : S.val) : ∃! k, I false k (x i) ∧ I true k (y i) :=
      cover _ _ (hfar i (mem_differing.mp i.property))
    let f : ↑S.val → K := fun i => (unique i).exists.choose
    have hf (i : S.val) : I false (f i) (x i) ∧ I true (f i) (y i) :=
      (unique i).exists.choose_spec
    let g : {i // i ∉ S.val} → A := fun i => x i
    refine ⟨⟨S, f, g⟩, ⟨⟨fun i => (hf i).1, fun _ => rfl⟩,
      ⟨fun i => (hf i).2, fun i => ?_⟩⟩, ?_⟩
    · exact not_ne_iff.mp (fun h => i.property (mem_differing.mpr h))
    · rintro ⟨T, f', g'⟩ ⟨hx, hy⟩
      have he : T = S := Subtype.ext (active_eq_differing irrefl cross hx hy)
      subst T
      have hfg : f' = f := funext fun i => (unique i).unique ⟨hx.1 i, hy.1 i⟩ (hf i)
      have hgg : g' = g := funext fun i => hx.2 i
      cases hfg
      cases hgg
      rfl
  · rintro ⟨r, ⟨hx, hy⟩, _⟩
    exact supported_of_incident irrefl cross hx hy

/-- Number of far coordinates across a rectangle. -/
theorem count_far_cross [DecidableRel far]
    (irrefl : ∀ a, ¬ far a a)
    (cross : ∀ {k x y}, I false k x → I true k y → far x y)
    {r : Key ι A K p} {x y : ι → A} (hx : Incident I false r x)
    (hy : Incident I true r y) :
    (Finset.univ.filter fun i => far (x i) (y i)).card = p := by
  have h := supported_of_incident irrefl cross hx hy
  suffices Finset.univ.filter (fun i => far (x i) (y i)) = differing x y by
    rw [this, h.1]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_differing]
  exact ⟨fun hf he => irrefl _ (he ▸ hf), h.2 i⟩

omit [DecidableEq A] in
/-- Inner side separation gives zero far coordinates within either outer side. -/
theorem count_far_same [DecidableRel far]
    (irrefl : ∀ a, ¬ far a a)
    (sep : ∀ {side k x y}, I side k x → I side k y → ¬ far x y)
    {side : Bool} {r : Key ι A K p} {x y : ι → A}
    (hx : Incident I side r x) (hy : Incident I side r y) :
    (Finset.univ.filter fun i => far (x i) (y i)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i _
  by_cases hi : i ∈ r.1.val
  · exact sep (hx.1 ⟨i, hi⟩) (hy.1 ⟨i, hi⟩)
  · have he := (hx.2 ⟨i, hi⟩).symm.trans (hy.2 ⟨i, hi⟩)
    change x i = y i at he
    rw [he]
    exact irrefl _

open scoped Classical in
omit [DecidableEq A] in
/-- Outer incidence is the number of choices of active coordinates times the product
of the inner incidence bounds on those coordinates. -/
theorem card_incident_le [Fintype K] [Fintype A] (side : Bool) (x : ι → A) {B : ℕ}
    (h : ∀ i, Fintype.card {r : K // I side r (x i)} ≤ B) :
    Fintype.card {r : Key ι A K p // Incident I side r x} ≤
      (Fintype.card ι).choose p * B ^ p := by
  have h' := Rectangles.card_incident_active_complement p K A (fun i r => I side r (x i)) x h
  calc
    _ = Nat.card {r : Key ι A K p // Incident I side r x} := (@Nat.card_eq_fintype_card _ _).symm
    _ ≤ _ := by
      simp only [← Nat.card_eq_fintype_card] at h'
      rw [← Nat.card_eq_fintype_card (α := ι)]
      exact h'

end OuterRectangles

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRectangles
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directed rectangles for distinct binary letters

An ordered pair of distinct `k`-bit letters determines its first differing bit,
its common prefix, and the bit on the source side. These data index rectangles
partitioning the unequal pairs. Each letter occurs in exactly `k` rectangles on
each side, even though the alphabet has `2 ^ k` letters.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LetterRectangles

noncomputable abbrev Letter (k : ℕ) := Fin k → Bool

noncomputable abbrev Key (k : ℕ) := (i : Fin k) × ((Fin i.val → Bool) × Bool)

noncomputable def letterPrefix {k : ℕ} (x : Letter k) (i : Fin k) : Fin i.val → Bool :=
  fun j => x ⟨j, lt_trans j.isLt i.isLt⟩

/-- The orientation of the key is always the source letter's bit. -/
noncomputable def keyAt {k : ℕ} (side : Bool) (x : Letter k) (i : Fin k) : Key k :=
  ⟨i, letterPrefix x i, if side then !(x i) else x i⟩

/-- `false` selects the source side and `true` the destination side. -/
noncomputable def Incident {k : ℕ} (side : Bool) (r : Key k) (x : Letter k) : Prop :=
  r = keyAt side x r.1

noncomputable instance instDecidableIncident {k : ℕ} (side : Bool) (r : Key k) (x : Letter k) : Decidable (Incident side r x) :=
  inferInstanceAs (Decidable (r = keyAt side x r.1))

/-- For a fixed source or destination letter there is exactly one incident key
at every possible differing bit position. -/
noncomputable def incidentEquiv {k : ℕ} (side : Bool) (x : Letter k) :
    {r : Key k // Incident side r x} ≃ Fin k where
  toFun r := r.val.1
  invFun i := ⟨keyAt side x i, rfl⟩
  left_inv r := Subtype.ext r.property.symm
  right_inv _ := rfl

theorem card_incident {k : ℕ} (side : Bool) (x : Letter k) :
    Fintype.card {r : Key k // Incident side r x} = k := by
  simpa using Fintype.card_congr (incidentEquiv side x)

theorem first_difference {k : ℕ} {x y : Letter k} {r : Key k}
    (hx : Incident false r x) (hy : Incident true r y) :
    x r.1 ≠ y r.1 ∧ ∀ j < r.1, x j = y j := by
  obtain ⟨i, pre, b⟩ := r
  simp only [Incident, keyAt, Bool.false_eq_true, ↓reduceIte, Sigma.mk.inj_iff,
    heq_eq_eq, true_and, Prod.mk.injEq] at hx hy
  constructor
  · have hb := hx.2.symm.trans hy.2
    cases hx' : x i <;> cases hy' : y i <;> simp_all
  · intro j hj
    exact congrFun (hx.1.symm.trans hy.1) ⟨j, hj⟩

theorem unequal_of_incident {k : ℕ} {x y : Letter k} {r : Key k}
    (hx : Incident false r x) (hy : Incident true r y) : x ≠ y := by
  intro h
  exact (first_difference hx hy).1 (congrFun h _)

theorem unequal_iff_unique {k : ℕ} (x y : Letter k) :
    x ≠ y ↔ ∃! r : Key k, Incident false r x ∧ Incident true r y := by
  classical
  constructor
  · intro h
    let s := Finset.univ.filter fun i => x i ≠ y i
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := s.min' hs
    have hi : i ∈ s := Finset.min'_mem _ _
    have hxy : x i ≠ y i := (Finset.mem_filter.mp hi).2
    have hpre : ∀ j < i, x j = y j := by
      intro j hj
      by_contra hne
      exact (not_le_of_gt hj) (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hdest : Incident true (keyAt false x i) y := by
      unfold Incident keyAt
      congr 2
      · funext j
        exact hpre ⟨j, lt_trans j.isLt i.isLt⟩ j.isLt
      · cases hx' : x i <;> cases hy' : y i <;> simp_all
    refine ⟨keyAt false x i, ⟨rfl, hdest⟩, ?_⟩
    intro r hr
    have hr' := first_difference hr.1 hr.2
    have hri : r.1 = i := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hr'.1 (hpre _ hlt)
      · exact hxy (hr'.2 _ hgt)
    exact hr.1.trans (congrArg (keyAt false x) hri)
  · rintro ⟨r, hr, _⟩
    exact unequal_of_incident hr.1 hr.2

end LetterRectangles

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rectangles for pairs of inner words at Hamming distance `p`

The rectangle records the differing coordinates, both letters at the first of them,
first-bit rectangle keys at the remaining differing coordinates, and the common
letters elsewhere. Fixing the two letters at the first coordinate ensures that no
two words on the same side can have distance `p`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FarRectangles

open LetterRectangles
open scoped Classical

noncomputable abbrev Word (h k : ℕ) := Fin h → Letter k
noncomputable abbrev Support (h p : ℕ) := {s : Finset (Fin h) // s.card = p}

variable {h p k : ℕ}

/-- The one active coordinate whose two letters are recorded in full. -/
noncomputable def anchor (hp : 0 < p) (s : Support h p) : s.val :=
  let hs : s.val.Nonempty := Finset.card_pos.mp (show 0 < s.val.card by simpa [s.property] using hp)
  ⟨s.val.min' hs, s.val.min'_mem hs⟩

noncomputable abbrev Key (h p k : ℕ) (hp : 0 < p) :=
  (s : Support h p) × ((Letter k × Letter k) ×
    (s.val.erase (anchor hp s) → LetterRectangles.Key k) ×
    ({i : Fin h // i ∉ s.val} → Letter k))

/-- The `false` and `true` sides of the open directed rectangle. -/
noncomputable def Incident {hp : 0 < p} (side : Bool) (r : Key h p k hp) (x : Word h k) : Prop :=
  r.2.1.1 ≠ r.2.1.2 ∧ (if side then r.2.1.2 else r.2.1.1) = x (anchor hp r.1) ∧
    (∀ i : r.1.val.erase (anchor hp r.1), LetterRectangles.Incident side (r.2.2.1 i) (x i)) ∧
    ∀ i : {i : Fin h // i ∉ r.1.val}, r.2.2.2 i = x i

theorem support_eq {hp : 0 < p} {r : Key h p k hp} {x y : Word h k}
    (hx : Incident false r x) (hy : Incident true r y) :
    r.1.val = Finset.univ.filter (fun i => x i ≠ y i) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    by_cases ha : i = anchor hp r.1
    · subst i
      exact hx.2.1 ▸ hy.2.1 ▸ hx.1
    · let j : r.1.val.erase (anchor hp r.1) := ⟨i, Finset.mem_erase.mpr ⟨ha, hi⟩⟩
      exact LetterRectangles.unequal_of_incident (hx.2.2.1 j) (hy.2.2.1 j)
  · intro hn
    by_contra hi
    exact hn ((hx.2.2.2 ⟨i, hi⟩).symm.trans (hy.2.2.2 ⟨i, hi⟩))

theorem distance_across {hp : 0 < p} {r : Key h p k hp} {x y : Word h k}
    (hx : Incident false r x) (hy : Incident true r y) : hammingDist x y = p :=
  (congrArg Finset.card (support_eq hx hy)).symm.trans r.1.property

theorem distance_same_side {hp : 0 < p} {r : Key h p k hp} {side : Bool} {x y : Word h k}
    (hx : Incident side r x) (hy : Incident side r y) : hammingDist x y < p := by
  have hsub : Finset.univ.filter (fun i => x i ≠ y i) ⊆ r.1.val.erase (anchor hp r.1) := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    apply Finset.mem_erase.mpr
    constructor
    · rintro rfl
      exact hn (hx.2.1.symm.trans hy.2.1)
    · by_contra hi
      exact hn ((hx.2.2.2 ⟨i, hi⟩).symm.trans (hy.2.2.2 ⟨i, hi⟩))
  exact (Finset.card_le_card hsub).trans_lt
    ((Finset.card_erase_lt_of_mem (anchor hp r.1).property).trans_eq r.1.property)

/-- Every ordered pair of far words lies in exactly one directed rectangle. -/
theorem distance_iff_unique (hp : 0 < p) (x y : Word h k) :
    hammingDist x y = p ↔ ∃! r : Key h p k hp, Incident false r x ∧ Incident true r y := by
  classical
  constructor
  · intro hdist
    let s : Support h p := ⟨Finset.univ.filter (fun i => x i ≠ y i), hdist⟩
    let a := anchor hp s
    have unequal (i : s.val) : x i ≠ y i := (Finset.mem_filter.mp i.2).2
    have each (i : s.val.erase a) :
        ∃! z, LetterRectangles.Incident false z (x i) ∧ LetterRectangles.Incident true z (y i) :=
      (LetterRectangles.unequal_iff_unique _ _).mp (unequal ⟨i, (Finset.mem_erase.mp i.2).2⟩)
    let keys := fun i : s.val.erase a => (each i).choose
    have hk (i : s.val.erase a) := (each i).choose_spec
    have heq (i : {i : Fin h // i ∉ s.val}) : x i = y i := by
      by_contra hn
      exact i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    refine ⟨⟨s, (x a, y a), keys, fun i => x i⟩,
      ⟨⟨unequal a, rfl, fun i => (hk i).1.1, fun _ => rfl⟩,
        ⟨unequal a, rfl, fun i => (hk i).1.2, heq⟩⟩, ?_⟩
    rintro ⟨s', ⟨xa, ya⟩, f, g⟩ ⟨hx, hy⟩
    have hs : s' = s := Subtype.ext (support_eq hx hy)
    subst s'
    obtain rfl : xa = x a := hx.2.1
    obtain rfl : ya = y a := hy.2.1
    obtain rfl : f = keys := funext fun i => (hk i).2 _ ⟨hx.2.2.1 i, hy.2.2.1 i⟩
    obtain rfl : g = fun i : {i : Fin h // i ∉ s.val} => x i := funext hx.2.2.2
    rfl
  · rintro ⟨r, ⟨hx, hy⟩, _⟩
    exact distance_across hx hy

theorem natCard_le {α : Type} (a : Fintype α) {n : ℕ} (ha : @Fintype.card α a ≤ n) :
    Nat.card α ≤ n := (@Nat.card_eq_fintype_card α a).trans_le ha

/-- A word lies on each side of at most one alphabet factor per anchor, and one
bit-position factor per other active coordinate, for every possible support. -/
theorem card_incident_le (hp : 0 < p) (side : Bool) (x : Word h k) :
    Fintype.card {r : Key h p k hp // Incident side r x} ≤
      h.choose p * (2 ^ k * k ^ (p - 1)) := by
  have hcard (i : Fin h) : Fintype.card {r : LetterRectangles.Key k //
      LetterRectangles.Incident side r (x i)} ≤ k := (LetterRectangles.card_incident _ _).le
  have bound := Rectangles.card_incident_anchor_complement p (LetterRectangles.Key k) (Letter k)
    (anchor hp) side (fun i r => LetterRectangles.Incident side r (x i)) x (B := k)
    (fun i => by simpa only [← Nat.card_eq_fintype_card] using hcard i)
  have hq : Fintype.card (Letter k) = 2 ^ k := by simp [Letter]
  rw [Fintype.card_fin, hq] at bound
  exact Nat.card_eq_fintype_card.symm.trans_le (natCard_le _ bound)

noncomputable abbrev Label (h k : ℕ) := Fin h → Word h k
noncomputable abbrev LabelKey (h p k : ℕ) (hp : 0 < p) := OuterRectangles.Key (Fin h) (Word h k) (Key h p k hp) p
noncomputable instance labelKeyFintype (h p k : ℕ) (hp : 0 < p) : Fintype (LabelKey h p k hp) := by
  letI : Fintype (Key h p k hp) := inferInstance
  letI : Fintype (Word h k) := inferInstance
  unfold LabelKey OuterRectangles.Key
  infer_instance

noncomputable abbrev LabelIncident {hp : 0 < p} (side : Bool) (r : LabelKey h p k hp) (x : Label h k) :=
  OuterRectangles.Incident (@Incident h p k hp) side r x

theorem not_far_self (hp : 0 < p) (x : Word h k) : ¬ hammingDist x x = p := by
  simpa using hp.ne

/-- The full off-diagonal support of the label matrix is a disjoint union of
rectangles. -/
theorem label_supported_iff_unique (hp : 0 < p) (x y : Label h k) :
    (hammingDist x y = p ∧ ∀ i, x i ≠ y i → hammingDist (x i) (y i) = p) ↔
      ∃! r : LabelKey h p k hp, LabelIncident false r x ∧ LabelIncident true r y :=
  OuterRectangles.supported_iff_unique (not_far_self hp) (fun hx hy => distance_across hx hy)
    (fun x y => (distance_iff_unique hp x y).mp) x y

theorem label_supported_of_incident {hp : 0 < p} {r : LabelKey h p k hp} {x y : Label h k}
    (hx : LabelIncident false r x) (hy : LabelIncident true r y) :
    hammingDist x y = p ∧ ∀ i, x i ≠ y i → hammingDist (x i) (y i) = p :=
  OuterRectangles.supported_of_incident (not_far_self hp) (fun hx hy => distance_across hx hy) hx hy

theorem count_far_across {hp : 0 < p} {r : LabelKey h p k hp} {x y : Label h k}
    (hx : LabelIncident false r x) (hy : LabelIncident true r y) :
    (Finset.univ.filter fun i => hammingDist (x i) (y i) = p).card = p :=
  OuterRectangles.count_far_cross (not_far_self hp) (fun hx hy => distance_across hx hy) hx hy

theorem count_far_same_side {hp : 0 < p} {side : Bool} {r : LabelKey h p k hp} {x y : Label h k}
    (hx : LabelIncident side r x) (hy : LabelIncident side r y) :
    (Finset.univ.filter fun i => hammingDist (x i) (y i) = p).card = 0 :=
  OuterRectangles.count_far_same (I := @Incident h p k hp) (far := fun a b => hammingDist a b = p) (not_far_self hp) (fun hx hy => (distance_same_side hx hy).ne) hx hy

/-- Per-endpoint incidence of the full outer rectangles, with the constants
in the fixed word length and distance made explicit. -/
theorem card_label_incident_le (hp : 0 < p) (side : Bool) (x : Label h k) :
    Fintype.card {r : LabelKey h p k hp // LabelIncident side r x} ≤
      h.choose p * (h.choose p * (2 ^ k * k ^ (p - 1))) ^ p := by
  have bound := OuterRectangles.card_incident_le (p := p) side x
    (fun i => card_incident_le hp side (x i))
  rw [Fintype.card_fin] at bound
  exact Nat.card_eq_fintype_card.symm.trans_le (natCard_le _ bound)

end FarRectangles

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_VisitedCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical cells visited by a deterministic multitape execution -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- A partial deterministic transition has a unique state after any specified number of steps. -/
theorem trace_endpoint_unique {X : Type*} {step : X → Option X}
    {x y z : X} {n : ℕ} (hy : Trace step x n y) (hz : Trace step x n z) : y = z := by
  suffices h : ∀ m w, Trace step x m w → n = m → y = w from h n z hz rfl
  clear hz z
  induction hy with
  | nil x =>
    intro m w hw he
    cases hw with
    | nil => rfl
    | cons => omega
  | @cons x a y n hxa _ ih =>
    intro m w hw he
    cases hw with
    | nil => omega
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      exact ih k w hb (by omega)

variable {A Q I : Type}

variable [Fintype I] {m : TM.Rule A Q I} {init : TM.Config A Q I}
  {steps : ℕ}

/-- A separate interval on each tape suffices. The space charge is the sum of the
interval lengths, including both endpoints, regardless of how often a head moves. -/
theorem visitsAtMost_of_tape_fences (lo hi : I → ℤ)
    (hpos : ∀ u ≤ steps, ∀ c : TM.Config A Q I, Trace (TM.advance m) init u c →
      ∀ i : I, lo i ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ hi i) :
    VisitsAtMost m init steps (∑ i : I, (hi i + 1 - lo i).toNat) := by
  classical
  let cells (i : I) := (Finset.Icc (lo i) (hi i)).map (Function.Embedding.sectR i ℤ)
  refine ⟨Finset.univ.biUnion cells, ?_, ?_⟩
  · simpa [cells, Int.card_Icc] using
      (Finset.card_biUnion_le (s := Finset.univ) (t := cells))
  · intro u hu c hc i
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_map.mpr ⟨(c.tape i).pos, Finset.mem_Icc.mpr (hpos u hu c hc i), rfl⟩⟩

/-- Common endmarks give a tape-count times interval-length bound. -/
theorem visitsAtMost_of_common_fence (lo hi : ℤ)
    (hpos : ∀ u ≤ steps, ∀ c : TM.Config A Q I, Trace (TM.advance m) init u c →
      ∀ i : I, lo ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ hi) :
    VisitsAtMost m init steps (Fintype.card I * (hi + 1 - lo).toNat) := by
  simpa using visitsAtMost_of_tape_fences (fun _ => lo) (fun _ => hi) hpos

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionChunkSwap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exchanging a compiled pair of chunks in the canonical array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Adic IntegerMultiplication.Packed
open IntegerMultiplication.Code

namespace PositionProgram

noncomputable def swapOf (q : Fin 3 × Fin 3) : ChunkSwap :=
  if q.1 = 0 ∨ q.2 = 0 then
    if q.1 = 1 ∨ q.2 = 1 then .middleRight else .leftRight
  else .leftMiddle

noncomputable def coord {A : Type} (a : A × A × A) (c : Fin 3) : A :=
  if c = 0 then a.1 else if c = 1 then a.2.1 else a.2.2

theorem coord_swap {A : Type} (a : A × A × A) (s d : Fin 3) (hd : s ≠ d) (c : Fin 3) :
    coord ((swapOf (s,d)).apply a) c.rev = coord a ((Equiv.swap s d c).rev) := by
  fin_cases s <;> fin_cases d <;> fin_cases c <;> first | contradiction | rfl

open IntegerMultiplication.Staff

end PositionProgram
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric syntax and compiler sites for structured P192 programs

A look instruction stores its complete finite branch table. A site stores the
codes for the enclosing ties as well as the code for the current instruction.
The constructor rules below build these data directly from a program family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

/-- A numeric instruction begins with its opcode followed by its operands.
The branches of a look use the same order as the P192 compiler. -/
noncomputable def key : Prog A → ℕ
  | .pass => Encodable.encode ([0] : List ℕ)
  | .push i a => Encodable.encode [1, i, letter a]
  | .pop i => Encodable.encode [2, i]
  | .look i f => Encodable.encode (3 :: i :: Prog.options.map (fun a => key (f a)))
  | .join p q => Encodable.encode [4, key p, key q]
  | .tie p => Encodable.encode [5, key p]
  | .again i => Encodable.encode [6, i]

theorem key_injective : Function.Injective (key letter) := by
  intro p
  induction p with
  | look i f ih =>
    intro q h
    cases q <;> simp only [key, Encodable.encode_inj, List.cons.injEq] at h
    all_goals try omega
    obtain ⟨_, rfl, h⟩ := h
    congr 1
    funext a
    exact ih a ((List.map_inj_left.mp h) a (Prog.mem_options a))
  | join p q ih jh =>
    intro r h
    cases r <;> simp [key] at h
    exact congrArg₂ Prog.join (ih h.1) (jh h.2)
  | tie p ih =>
    intro r h
    cases r <;> simp [key] at h
    exact congrArg Prog.tie (ih h)
  | _ =>
    intro q h
    cases q <;> simp_all [key, letter.injective.eq_iff]

noncomputable abbrev Site := List ℕ × ℕ
noncomputable abbrev File := ℕ × List Site

noncomputable def site (p : Prog.Loc A) : Site := (p.1.map (key letter), key letter p.2)

theorem site_injective : Function.Injective (site letter) := by
  rintro ⟨g,p⟩ ⟨h,q⟩ e
  obtain ⟨e,f⟩ := Prod.mk.inj e
  exact Prod.ext (List.map_injective_iff.mpr (key_injective letter) e) (key_injective letter f)

/-- The exact compiler traversal, with its pointer keys represented by numbers. -/
noncomputable def file (p : Prog A) : File := (key letter p, (Prog.sites [] p).map (site letter))

theorem sites_append (p : Prog A) (Γ Δ : Scope A) :
    Prog.sites (Γ ++ Δ) p = (Prog.sites Γ p).map (fun s => (s.1 ++ Δ, s.2)) := by
  induction p generalizing Γ with
  | look i f ih =>
    rw [Prog.sites.eq_def, Prog.sites.eq_def (Γ := Γ)]
    simp only [List.map_cons, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro a _
    exact ih a Γ
  | join p q ih jh =>
    rw [Prog.sites.eq_def, Prog.sites.eq_def (Γ := Γ)]
    simp only [List.map_cons, List.map_append, ih Γ, jh Γ]
  | tie p ih =>
    rw [Prog.sites.eq_def, Prog.sites.eq_def (Γ := Γ)]
    exact congrArg (List.cons _) (ih (p :: Γ))
  | _ => rw [Prog.sites.eq_def, Prog.sites.eq_def (Γ := Γ)]; rfl

/-- Attach an enclosing tie to all sites in the body. -/
noncomputable def enclose (p : ℕ) (s : Site) : Site := (s.1 ++ [p], s.2)

/-- Store a root and its already enumerated descendants. -/
noncomputable def root (fields : List ℕ) (children : List Site) : File :=
  let n := Encodable.encode fields
  (n, ([],n) :: children)

theorem file_join (p q : Prog A) : file letter (.join p q) =
    root [4, (file letter p).1, (file letter q).1] ((file letter p).2 ++ (file letter q).2) := by
  rw [file,Prog.sites.eq_def]
  simp only [List.map_cons, List.map_append]
  rfl

theorem file_tie (p : Prog A) : file letter (.tie p) =
    root [5,(file letter p).1] ((file letter p).2.map (enclose (file letter p).1)) := by
  rw [file, Prog.sites.eq_def]
  change (_, (([],p.tie) :: Prog.sites [p] p).map (site letter)) = _
  rw [show [p] = ([] : Scope A) ++ [p] from rfl, sites_append]
  simp only [List.map_cons, List.map_map, root, key, file, site, enclose, List.map_append,
    List.map_nil, List.map_cons, Function.comp_def]

theorem file_look (i : ℕ) (f : Option A → Prog A) :
    file letter (.look i f) = root
      (3 :: i :: Prog.options.map (fun a => (file letter (f a)).1))
      (Prog.options.flatMap fun a => (file letter (f a)).2) := by
  rw [file, Prog.sites.eq_def]
  simp only [List.map_cons, List.map_flatMap]
  rfl

/-- The fixed four-letter alphabet used by tree-stack programs. -/
noncomputable def ltr : Code.Ltr ↪ ℕ where
  toFun
    | .bit false => 0
    | .bit true => 1
    | .node => 2
    | .sep => 3
  inj' := by
    rintro (⟨_ | _⟩ | _ | _) (⟨_ | _⟩ | _ | _) <;> simp

noncomputable def joinFile (p q : File) : File := root [4,p.1,q.1] (p.2 ++ q.2)
noncomputable def tieFile (p : File) : File := root [5,p.1] (p.2.map (enclose p.1))
noncomputable def lookFile (i : ℕ) (branches : List File) : File :=
  root (3 :: i :: branches.map Prod.fst) (branches.flatMap Prod.snd)

theorem joinFile_file (p q : Prog A) :
    joinFile (file letter p) (file letter q) = file letter (.join p q) :=
  (file_join ..).symm

theorem tieFile_file (p : Prog A) : tieFile (file letter p) = file letter (.tie p) :=
  (file_tie ..).symm

theorem lookFile_file (i : ℕ) (f : Option A → Prog A) :
    lookFile i (Prog.options.map (fun a => file letter (f a))) = file letter (.look i f) := by
  rw [file_look]
  simp [lookFile, List.flatMap_map, Function.comp_def]

theorem primrec_root : Primrec₂ root := by
  have hk : Primrec fun v : List ℕ × List Site => Encodable.encode v.1 :=
    Primrec.encode.comp Primrec.fst
  exact hk.pair (Primrec.list_cons.comp ((Primrec.const []).pair hk) Primrec.snd)

theorem primrec_joinFile : Primrec₂ joinFile := by
  apply primrec_root.comp _ (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_cons.comp (Primrec.const 4)
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])))

theorem primrec_tieFile : Primrec tieFile := by
  have en : Primrec₂ enclose :=
    (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair
      (Primrec.snd.comp Primrec.snd)
  apply primrec_root.comp _ (Primrec.list_map Primrec.snd
    (en.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  exact Primrec.list_cons.comp (Primrec.const 5) (Primrec.list_cons.comp Primrec.fst
    (Primrec.const []))

theorem primrec_lookFile : Primrec₂ lookFile := by
  apply primrec_root.comp _ (Primrec.list_flatMap Primrec.snd (Primrec.snd.comp Primrec.snd).to₂)
  exact Primrec.list_cons.comp (Primrec.const 3)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_map Primrec.snd
      (Primrec.fst.comp Primrec.snd).to₂))

variable {X : Type} [Primcodable X]

/-- Effective generation includes all sites of the ensuing compiler run. -/
noncomputable def Effective (p : X → Prog A) : Prop := Computable (fun x => file letter (p x))

theorem effective_const (p : Prog A) : Effective letter (fun _ : X => p) := Computable.const _

theorem computable_options_map {I B : Type} [Primcodable B] (l : List I) (f : I → X → B)
    (hf : ∀ i ∈ l, Computable (f i)) : Computable fun x => l.map (fun i => f i x) := by
  induction l with
  | nil => exact Computable.const []
  | cons a l ih => exact Computable.list_cons.comp (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem effective_look {i : X → ℕ} {f : X → Option A → Prog A} (hi : Computable i)
    (hf : ∀ a, Effective letter (fun x => f x a)) : Effective letter (fun x => .look (i x) (f x)) := by
  have hb := computable_options_map Prog.options (fun a x => file letter (f x a)) (fun a _ => hf a)
  exact (primrec_lookFile.to_comp.comp hi hb).of_eq (fun x => lookFile_file ..)

namespace Effective

variable {letter} {p q : X → Prog A}

theorem join (hp : Effective letter p) (hq : Effective letter q) :
    Effective letter (fun x => .join (p x) (q x)) :=
  (primrec_joinFile.to_comp.comp hp hq).of_eq (fun _ => joinFile_file ..)

theorem tie (hp : Effective letter p) : Effective letter (fun x => .tie (p x)) :=
  (primrec_tieFile.to_comp.comp hp).of_eq (fun _ => tieFile_file ..)

end Effective

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordStack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positions of compiled stack-machine heads

The P192 stack compiler keeps the bottom (the address just beyond the last
symbol) fixed, even when an empty stack is popped. Thus restoring a stack
also restores its physical tape and head. A time bound on one call confines
the heads throughout that call, so successive calls can reuse the same cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication
open IntegerMultiplication.SM
open IntegerMultiplication.TM (Tape)

variable {A Q I : Type}

theorem action_bottom (a : Action A) (T : Tape (Option A)) (s : List A)
    (h : T.view = display s) :
    let S := T.apply (a.first (T.view 0))
    (S.apply (a.second (S.view 0))).pos + ((a.perform s).length : ℤ) =
      T.pos + (s.length : ℤ) := by
  cases a <;> cases s <;>
    simp [Tape.apply, Action.first, Action.second, Action.perform, h, TM.Move.shift] <;> omega

/-- Displacement of any physical head over any trace (in particular over any prefix). -/
theorem head_excursion {m : TM.Rule A Q I} {x y : TM.Config A Q I} {t : ℕ}
    (run : Trace (TM.advance m) x t y) (i : I) :
    (x.tape i).pos - (t : ℤ) ≤ (y.tape i).pos ∧
      (y.tape i).pos ≤ (x.tape i).pos + (t : ℤ) := by
  induction run with
  | nil => simp
  | @cons x z y t step _ ih =>
    cases op : m x.pc (fun j => (x.tape j).view 0) with
    | none => simp [TM.advance, op] at step
    | some cmds =>
      simp only [TM.advance, op, Option.map_some, Option.some.injEq] at step
      subst z
      have : -1 ≤ (cmds.2 i).2.shift ∧ (cmds.2 i).2.shift ≤ 1 := by
        cases (cmds.2 i).2 <;> decide
      dsimp [Tape.apply] at ih
      omega

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prefix bounds for stack compilation

A uniform cap on the live height of a compiled stack gives one absolute
interval containing every physical head position, including the intermediate
step of the two-step compiler. Repeated visits consume no extra cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Split an exact execution after any specified number of its transitions. -/
theorem trace_split {X : Type*} {s : X → Option X} {x y : X} {n k : ℕ}
    (run : Trace s x n y) (hk : k ≤ n) :
    ∃ z, Trace s x k z ∧ Trace s z (n-k) y := by
  induction run generalizing k with
  | nil x =>
    have : k = 0 := by omega
    subst k
    exact ⟨x, .nil _, .nil _⟩
  | @cons x u y n step rest ih =>
    cases k with
    | zero => exact ⟨x, .nil _, by simpa using Trace.cons step rest⟩
    | succ k =>
      obtain ⟨z, hx, hy⟩ := ih (k := k) (by omega)
      exact ⟨z, by simpa [Nat.add_comm] using Trace.cons step hx, by simpa [Nat.add_comm] using hy⟩

section
variable {A Q I : Type} {m : TM.Rule A Q I} {lo hi : I → ℤ}
  {x y z : TM.Config A Q I} {s t : ℕ}

/-- A physical run whose heads stay in the given absolute tape intervals. -/
noncomputable def FencedRun (m : TM.Rule A Q I) (lo hi : I → ℤ) (x : TM.Config A Q I) (t : ℕ)
    (z : TM.Config A Q I) : Prop :=
  Trace (TM.advance m) x t z ∧
    ∀ u ≤ t, ∀ c, Trace (TM.advance m) x u c → ∀ i,
      lo i ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ hi i

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolSegments
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space accounting for a sequence of short stack-machine calls

One transition adds at most one letter to each stack. A computation split at
configurations where the stacks are small therefore has a space bound from
the largest single call, regardless of how many calls precede it.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication

variable {A Q I : Type} {m : SM.Rule A Q I}

/-- A stack-height cap throughout an actual run, including both endpoints. -/
structure Segment (m : SM.Rule A Q I) (x : SM.Config A Q I) (ticks : ℕ)
    (y : SM.Config A Q I) (capacity : ℕ) : Prop where
  run : Trace (SM.advance m) x ticks y
  height : ∀ {k u}, k ≤ ticks → Trace (SM.advance m) x k u →
    ∀ j, (u.stack j).length ≤ capacity

theorem stack_growth {x y : SM.Config A Q I} {t : ℕ}
    (h : Trace (SM.advance m) x t y) (j : I) :
    (y.stack j).length ≤ (x.stack j).length + t := by
  induction h with
  | nil => simp
  | @cons x u y n h _ ih =>
    cases a : m x.pc (SM.tops x) with
    | none => simp [SM.advance, a] at h
    | some acts =>
      simp only [SM.advance, a, Option.map_some, Option.some.injEq] at h
      subst u
      have hs : ((SM.perform x acts).stack j).length ≤ (x.stack j).length + 1 := by
        change ((acts.2 j).perform (x.stack j)).length ≤ _
        cases acts.2 j <;> simp [SM.Action.perform]
        omega
      omega

/-- A time bound on an individual call bounds every intermediate height. -/
theorem Segment.of_cost {x y : SM.Config A Q I} {t H B : ℕ}
    (run : Trace (SM.advance m) x t y)
    (start : ∀ j, (x.stack j).length ≤ H) (cost : t ≤ B) :
    Segment m x t y (H+B) := by
  refine ⟨run, fun {k u} hk h j => ?_⟩
  have := stack_growth h j
  have := start j
  omega

theorem Segment.mono {x y : SM.Config A Q I} {t H H' : ℕ}
    (s : Segment m x t y H) (bound : H ≤ H') : Segment m x t y H' :=
  ⟨s.run, fun hk h j => (s.height hk h j).trans bound⟩

theorem trace_drop {X : Type*} {s : X → Option X} {x y z : X} {n t : ℕ}
    (h : Trace s x n y) (h' : Trace s x t z) (hn : n ≤ t) : Trace s y (t-n) z := by
  induction h generalizing t with
  | nil => simpa using h'
  | @cons x u y n hx _ ih =>
    cases h' with
    | nil => omega
    | @cons _ v _ t hx' h' =>
      have e : u = v := Option.some.inj (hx.symm.trans hx')
      subst v
      rw [show 1+t-(1+n) = t-n by omega]; exact ih h' (by omega)

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonTapes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a machine to a common set of physical tapes

Every extra head stays still and preserves the symbol under it. Thus embedding the old
tape indices preserves the exact step count. Each additional head contributes just its
initial position to the visited-cell count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonTapes

open IntegerMultiplication TM
variable {A Q I J : Type} (e : I ↪ J)

noncomputable def extend {B : Type} (f : I → B) (other : J → B) (j : J) : B := by
  classical
  exact if h : ∃ i, e i = j then f h.choose else other j

@[simp] theorem extend_apply {B : Type} (f : I → B) (other : J → B) (i : I) :
    extend e f other (e i) = f i := by
  classical
  let h : ∃ k, e k = e i := ⟨i, rfl⟩
  simp only [extend, dite_eq_left h]
  exact congrArg f (e.injective h.choose_spec)

/-- A finite-table rule on the extended set of tapes. -/
noncomputable def rule (m : Rule A Q I) : Rule A Q J := fun q r =>
  (m q (r ∘ e)).map fun (q', op) =>
    (q', extend e op (fun j => (r j, Move.stay)))

noncomputable def config (other : J → Tape A) (c : Config A Q I) : Config A Q J :=
  ⟨c.pc, extend e c.tape other⟩

end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSelectorAlign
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

/-- A column with `n + 1` bit positions, stored in slot order. -/
noncomputable abbrev Column : ℕ → Type
  | 0 => Bool
  | n+1 => Bool × Column n

/-- Convert an indexed address column to its physical nested-pair encoding. -/
noncomputable def ofFn : (n : ℕ) → (Fin (n+1) → Bool) → Column n
  | 0, f => f 0
  | n+1, f => (f 0, ofFn n (fun i => f i.succ))

/-- Read a slot using its position in the fixed column. -/
noncomputable def get : (n : ℕ) → Column n → Fin (n+1) → Bool
  | 0, c, _ => c
  | n+1, c, i => Fin.cases c.1 (get n c.2) i

@[simp] theorem get_ofFn : ∀ (n : ℕ) (f : Fin (n+1) → Bool),
    get n (ofFn n f) = f
  | 0, f => by funext i; exact congrArg f (Fin.ext (by omega))
  | n+1, f => by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa only [get, ofFn, Fin.cases_succ] using
      congrFun (get_ofFn n (fun j => f j.succ)) j

@[simp] theorem ofFn_get : ∀ (n : ℕ) (c : Column n),
    ofFn n (get n c) = c
  | 0, c => rfl
  | n+1, ⟨b,c⟩ => by simp [ofFn, get, ofFn_get n c]

end KernelSelectorAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionEffectiveSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical command for a variable position sweep

The command consumes each serialized stage descriptor and calls the supplied
dispatcher on that descriptor and the current array. Its syntax and register
bound are uniform in the number of stages.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication Code GeneratorSyntax

noncomputable def passProduct {A D : Type*} (run : A → Equiv.Perm D) : List A → Equiv.Perm D
  | [] => Equiv.refl _
  | a::l => (run a).trans (passProduct run l)

theorem passProduct_apply {A D : Type*} (run : A → Equiv.Perm D) (stages : List A) (d : D) :
    passProduct run stages d = stages.foldl (fun q a => run a q) d := by
  induction stages generalizing d with
  | nil => rfl
  | cons a l ih => exact ih (run a d)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CoprimeBox
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deterministic construction of the coprime axes

Instead of testing for primes in short intervals, test gcd against twice the
product of the moduli already selected. These tests deterministically produce
odd, pairwise coprime axis lengths. The quadratic Jacobsthal bound guarantees a
successful test because the accumulated product has at most `k+1` prime divisors.
The search window is a polynomial in `k` and is specified independently of the
constant in the Jacobsthal theorem.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CoprimeBox

theorem prime_count_of_size {p k : ℕ} (hp : 0 < p) (hb : p ≤ 2 ^ k) :
    p.primeFactors.card ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ p.primeFactors.card = ∏ _ ∈ p.primeFactors, 2 := by simp
    _ ≤ ∏ q ∈ p.primeFactors, q := Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
    _ ≤ p := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd p)
    _ ≤ _ := hb

end CoprimeBox

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit array sizes for fixed-point convolution

With the parameters of the integer multiplication algorithm the packed array
has bit volume between `n` and `48*n`. These estimates include the partial
last digit, all invalid box addresses, and padding to a power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

/-- Bits in a radix digit. The logarithmic algorithm uses this for `n ≥ 2`. -/
noncomputable def width (n : ℕ) : ℕ := Nat.clog 2 n

/-- Number of radix digits, including a possibly short most significant digit. -/
noncomputable def count (n : ℕ) : ℕ := n ⌈/⌉ width n

/-- Address width and number of slots of the padded array. -/
noncomputable def addressBits (n : ℕ) : ℕ := Nat.clog 2 (4 * count n)

noncomputable def capacity (n : ℕ) : ℕ := 2 ^ addressBits n

theorem square_le_two_pow_succ (b : ℕ) : b ^ 2 ≤ 2 ^ (b + 1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    by_cases h : b < 3
    · interval_cases b <;> decide
    · rw [pow_succ 2 (b + 1)]
      have hx : (b+1)^2 ≤ 2*b^2 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ b-1 by omega)]
      omega

theorem width_pos {n : ℕ} (hn : 2 ≤ n) : 0 < width n := Nat.clog_pos (by decide) hn

theorem width_le (n : ℕ) : width n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le

theorem count_mul_width {n : ℕ} (hn : 2 ≤ n) :
    n ≤ width n * count n ∧ width n * count n ≤ 2*n := by
  have hb := width_pos hn
  constructor
  · exact (ceilDiv_le_iff_le_mul hb).1 (le_refl (count n))
  · have h := Nat.div_mul_le_self (n + width n - 1) (width n)
    unfold count
    rw [Nat.ceilDiv_eq_add_pred_div, mul_comm]
    have := width_le n
    omega

theorem count_pos {n : ℕ} (hn : 2 ≤ n) : 0 < count n := by
  have h := (count_mul_width hn).1
  by_contra! hh
  simp [Nat.eq_zero_of_le_zero hh] at h
  omega

theorem count_le {n : ℕ} (hn : 2 ≤ n) : count n ≤ n := by
  apply (ceilDiv_le_iff_le_mul (width_pos hn)).2
  simpa using Nat.mul_le_mul_right n (width_pos hn)

/-- Rounding the address width up costs less than a factor of two in slots. -/
theorem capacity_bounds {n : ℕ} (hn : 2 ≤ n) :
    4 * count n ≤ capacity n ∧ capacity n < 8 * count n := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have hh := count_pos hn
  have hh' : 1 < 4 * count n := by omega
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hh'
  have hk : 0 < addressBits n := Nat.clog_pos (by decide) hh'
  change 2^(addressBits n-1) < _ at hl
  unfold capacity
  rw [show addressBits n = addressBits n - 1 + 1 by omega, pow_succ]
  omega

theorem addressBits_le {n : ℕ} (hn : 2 ≤ n) : addressBits n ≤ width n + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have h := (count_le hn).trans (Nat.le_pow_clog (by decide : 1 < 2) n)
  change count n ≤ 2^width n at h
  omega

theorem width_le_twice_addressBits {n : ℕ} (hn : 2 ≤ n) : width n ≤ 2 * addressBits n := by
  have hb := width_pos hn
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  change 2^(width n - 1) < n at hp
  have hpow : 2^(width n + 1) < 4*n := by
    rw [show width n + 1 = (width n - 1) + 2 by omega, pow_add]
    omega
  have hsq := (square_le_two_pow_succ (width n)).trans hpow.le
  have hpack := (count_mul_width hn).1
  have hwb : width n ≤ 4 * count n := by
    apply Nat.le_of_mul_le_mul_left (a := width n)
    · nlinarith only [hsq, hpack]
    · exact hb
  have hN := (capacity_bounds hn).1
  apply Nat.clog_le_of_le_pow
  calc
    n ≤ width n * count n := hpack
    _ ≤ capacity n * capacity n := Nat.mul_le_mul (hwb.trans hN) (by omega)
    _ = _ := by rw [Nat.mul_comm 2, pow_mul, pow_two]; rfl

/-- The full record array has linear bit volume including padding. -/
theorem packed_volume {n : ℕ} (hn : 2 ≤ n) :
    n ≤ capacity n * addressBits n ∧ capacity n * addressBits n ≤ 48*n := by
  obtain ⟨hpack,hpad⟩ := count_mul_width hn
  obtain ⟨hlo,hhi⟩ := capacity_bounds hn
  have hw := width_le_twice_addressBits hn
  have hk := addressBits_le hn
  have hb := width_pos hn
  constructor
  · calc
      n ≤ width n * count n := hpack
      _ ≤ (2*addressBits n) * count n := Nat.mul_le_mul_right _ hw
      _ = 2 * count n * addressBits n := by ring
      _ ≤ capacity n * addressBits n := Nat.mul_le_mul_right _ (by omega)
  · calc
      capacity n * addressBits n ≤ (8*count n)*(3*width n) :=
        Nat.mul_le_mul hhi.le (by omega)
      _ = 24 * (width n * count n) := by ring
      _ ≤ 48*n := by omega

/-- Explicit comparison of the machine's binary address length with the
natural logarithm used in the final time bound. -/
theorem addressBits_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log n / Real.log 2 ≤ 2*addressBits n ∧
    (addressBits n : ℝ) ≤ 3 + Real.log n / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb := width_pos hn
  have hlow := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  change 2^(width n-1) < n at hlow
  have hhigh : n ≤ 2^width n := Nat.le_pow_clog (by decide) _
  have hl : Real.log ((2 : ℝ)^(width n-1)) ≤ Real.log n := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hlow.le
  have hu : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ)^width n) := by
    apply Real.log_le_log hn'
    exact_mod_cast hhigh
  rw [Real.log_pow, Nat.cast_sub hb, Nat.cast_one] at hl
  rw [Real.log_pow] at hu
  constructor
  · apply (div_le_iff₀ hlog).2
    have H : (width n : ℝ) ≤ 2 * addressBits n := by exact_mod_cast width_le_twice_addressBits hn
    exact hu.trans (mul_le_mul_of_nonneg_right H hlog.le)
  · have H : (addressBits n : ℝ) ≤ width n + 2 := by exact_mod_cast addressBits_le hn
    have h : (width n : ℝ) - 1 ≤ Real.log n / Real.log 2 := (le_div_iff₀ hlog).2 hl
    linarith

theorem addressBits_tendsto_atTop : Filter.Tendsto addressBits Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro t
  refine ⟨2^(2*t+1), fun n hn => ?_⟩
  have two : 2 ≤ n := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*t+1 by omega)) hn
  have h := Nat.clog_mono_right 2 hn
  rw [Nat.clog_pow 2 _ (by decide)] at h
  change 2*t+1 ≤ width n at h
  have := width_le_twice_addressBits two
  omega

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTRouting
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Balanced CRT merges on a padded box

A child permutation leaves its complementary coordinates fixed. Its inverse on the left
child recovers the controlling digits using just the left address. One parent merge then
performs independent translations on the right axes and fixes their padding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type}

/-- In-range coordinates are residues. Each axis can have its own set of padding addresses. -/
noncomputable abbrev Address (a : Fin d → ℕ) (E : Fin d → Type) := ∀ i, ZMod (a i) ⊕ E i

noncomputable abbrev Agrees (s : Finset (Fin d)) (x y : Address a E) :=
  ∀ i ∈ s, x i = y i

/-- A permutation confined to a block in both directions. In particular the inverse
decodes all digits in the block independently of every other block's current state. -/
structure BlockPerm (a : Fin d → ℕ) (E : Fin d → Type) (s : Finset (Fin d)) where
  perm : Equiv.Perm (Address a E)
  outside : ∀ x i, i ∉ s → perm x i = x i
  reads : ∀ x y, Agrees s x y → Agrees s (perm x) (perm y)
  inverseReads : ∀ x y, Agrees s x y → Agrees s (perm.symm x) (perm.symm y)

theorem BlockPerm.inverse_outside {s : Finset (Fin d)} (p : BlockPerm a E s)
    (x : Address a E) (i : Fin d) (h : i ∉ s) : p.perm.symm x i = x i := by
  simpa using (p.outside (p.perm.symm x) i h).symm

theorem agreeOnSubset {s t : Finset (Fin d)} (h : s ⊆ t)
    {x y : Address a E} (e : Agrees t x y) : Agrees s x y :=
  fun i hi => e i (h hi)

/-- A disjoint family of local computations can be carried out simultaneously.
The coordinate formula is a parallel application of the two child maps. -/
noncomputable def BlockPerm.parallel {l r : Finset (Fin d)} (left : BlockPerm a E l)
    (right : BlockPerm a E r) (hd : Disjoint l r) : BlockPerm a E (l ∪ r) where
  perm := left.perm.trans right.perm
  outside := by
    intro x i hi
    have h := Finset.notMem_union.mp hi
    exact (right.outside _ _ h.2).trans (left.outside _ _ h.1)
  reads := by
    intro x y h i hi
    by_cases hir : i ∈ r
    · apply right.reads _ _ _ i hir
      intro j hj
      have hjl : j ∉ l := fun h' => Finset.disjoint_left.mp hd h' hj
      rw [left.outside _ j hjl, left.outside _ j hjl]
      exact h j (Finset.mem_union_right _ hj)
    · obtain hil := (Finset.mem_union.mp hi).resolve_right hir
      change right.perm (left.perm x) i = right.perm (left.perm y) i
      rw [right.outside _ i hir, right.outside _ i hir]
      exact left.reads _ _ (agreeOnSubset Finset.subset_union_left h) i hil
  inverseReads := by
    intro x y h i hi
    by_cases hil : i ∈ l
    · apply left.inverseReads _ _ _ i hil
      intro j hj
      have hjr := Finset.disjoint_left.mp hd hj
      rw [right.inverse_outside _ j hjr, right.inverse_outside _ j hjr]
      exact h j (Finset.mem_union_left _ hj)
    · obtain hir := (Finset.mem_union.mp hi).resolve_left hil
      change left.perm.symm (right.perm.symm x) i = left.perm.symm (right.perm.symm y) i
      rw [left.inverse_outside _ i hil, left.inverse_outside _ i hil]
      exact right.inverseReads _ _ (agreeOnSubset Finset.subset_union_right h) i hir

/-- Rotate only valid axis positions. -/
noncomputable def translate {m : ℕ} {V : Type} (v : ZMod m) : Equiv.Perm (ZMod m ⊕ V) :=
  Equiv.sumCongr (Equiv.addRight v) (Equiv.refl V)

/-- A controlled block layer, with independent single-axis tables on the targets. -/
noncomputable def shear {l r : Finset (Fin d)} (hd : Disjoint l r)
    (delta : Address a E → ∀ i, ZMod (a i))
    (reads : ∀ x y, Agrees l x y → delta x = delta y) : BlockPerm a E (l ∪ r) := by
  let f (x : Address a E) : Address a E := fun i =>
    if i ∈ r then translate (delta x i) (x i) else x i
  let g (x : Address a E) : Address a E := fun i =>
    if i ∈ r then (translate (delta x i)).symm (x i) else x i
  have hf (x) : delta (f x) = delta x := reads _ _ fun i hi => ite_eq_right (Finset.disjoint_left.mp hd hi)
  have hg (x) : delta (g x) = delta x := reads _ _ fun i hi => ite_eq_right (Finset.disjoint_left.mp hd hi)
  refine ⟨⟨f, g, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    funext i
    change (if i ∈ r then (translate (delta (f x) i)).symm (f x i) else f x i) = x i
    by_cases hi : i ∈ r <;> simp [hi, hf, f]
  · intro x
    funext i
    change (if i ∈ r then translate (delta (g x) i) (g x i) else g x i) = x i
    by_cases hi : i ∈ r <;> simp [hi, hg, g]
  · intro x i hi
    exact ite_eq_right (Finset.notMem_union.mp hi).2
  · intro x y h i hi
    change f x i = f y i
    simp only [f, reads x y (agreeOnSubset Finset.subset_union_left h), h i hi]
  · intro x y h i hi
    change g x i = g y i
    simp only [g, reads x y (agreeOnSubset Finset.subset_union_left h), h i hi]

noncomputable def identityBlock (s : Finset (Fin d)) : BlockPerm a E s :=
  ⟨Equiv.refl _, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem parallel_left {l r : Finset (Fin d)} (p : BlockPerm a E l)
    (q : BlockPerm a E r) (hd : Disjoint l r) (x : Address a E) :
    Agrees l ((p.parallel q hd).perm x) (p.perm x) := by
  intro i hi
  exact q.outside (p.perm x) i (Finset.disjoint_left.mp hd hi)

theorem parallel_right {l r : Finset (Fin d)} (p : BlockPerm a E l)
    (q : BlockPerm a E r) (hd : Disjoint l r) (x : Address a E) :
    Agrees r ((p.parallel q hd).perm x) (q.perm x) := by
  apply q.reads
  exact fun i hi => p.outside x i (fun hl => Finset.disjoint_left.mp hd hl hi)

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTree
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The balanced tree for the tape CRT permutation

The indices of the axes are listed fastest first. Each interval splits after half its
axes, rounded down. Blocks of length zero are permitted so all levels are defined even
when the axis count is not a power of two. A block of length at most one requires no CRT
rotation, since its left child is empty.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTree

variable {α : Type*}

noncomputable def left (xs : List α) := xs.take (xs.length / 2)
noncomputable def right (xs : List α) := xs.drop (xs.length / 2)
noncomputable def children (xs : List α) := [left xs, right xs]

noncomputable def level : ℕ → List α → List (List α)
  | 0, xs => [xs]
  | t + 1, xs => (level t xs).flatMap children

/-- A balanced binary split sends a list of length at most twice the
capacity to two child lists of length at most the capacity. -/
theorem length_le_of_mem_children {xs ys : List α} {m : ℕ}
    (h : xs.length ≤ 2 * m) (hy : ys ∈ children xs) : ys.length ≤ m := by
  simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [left, List.length_take]
    omega
  · simp only [right, List.length_drop]
    omega

/-- Every node at depth t has length at most m when the input has
length at most m times two to the t. This includes empty child lists. -/
theorem length_le_of_mem_level {xs ys : List α} {t m : ℕ}
    (h : xs.length ≤ m * 2 ^ t) (hy : ys ∈ level t xs) : ys.length ≤ m := by
  induction t generalizing m ys with
  | zero =>
    simp only [level, List.mem_singleton] at hy
    simpa [hy] using h
  | succ t ih =>
    obtain ⟨p, hp, hy⟩ := List.mem_flatMap.mp hy
    apply length_le_of_mem_children (ys := ys) _ hy
    apply ih _ hp
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

@[simp] theorem append_halves (xs : List α) : left xs ++ right xs = xs :=
  List.take_append_drop ..

/-- The same partition described recursively down from the root. -/
theorem level_succ_eq (t : ℕ) (xs : List α) :
    level (t + 1) xs = level t (left xs) ++ level t (right xs) := by
  induction t with
  | zero => simp [level, children]
  | succ t ih =>
    simpa only [level, List.flatMap_append] using congrArg (List.flatMap children) ih

/-- Concatenating disjoint intervals in the order of a level recovers the entire input. -/
@[simp] theorem flatten_level (t : ℕ) (xs : List α) : (level t xs).flatten = xs := by
  induction t generalizing xs with
  | zero => simp [level]
  | succ t ih => rw [level_succ_eq, List.flatten_append, ih, ih, append_halves]

theorem pairwise_disjoint_level (t : ℕ) {xs : List α} (hx : xs.Nodup) :
    (level t xs).Pairwise List.Disjoint :=
  (List.nodup_flatten.mp (by simpa using hx : (level t xs).flatten.Nodup)).2

/-- All left children supply the control coordinates for the rotations at a depth. -/
noncomputable def controls (t : ℕ) (xs : List α) : List α := (level t xs).flatMap left

theorem controls_sublist (t : ℕ) (xs : List α) : (controls t xs).Sublist xs := by
  simpa only [List.flatMap_id, flatten_level, controls] using
    (List.Sublist.flatMap_right (level t xs) (g := id) (f := left)
      (fun l _ => List.take_sublist _ l))

theorem twice_controls_length_le (t : ℕ) (xs : List α) :
    2 * (controls t xs).length ≤ xs.length := by
  suffices h : ∀ nodes : List (List α), 2 * (nodes.flatMap left).length ≤ nodes.flatten.length by
    simpa only [controls, flatten_level] using h (level t xs)
  intro nodes
  induction nodes with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.flatten_cons, List.length_append,
      left, List.length_take] at *
    omega

theorem infix_of_mem_level {xs node : List α} {t : ℕ} (h : node ∈ level t xs) :
    node.IsInfix xs := by
  induction t generalizing node with
  | zero =>
    simp only [level, List.mem_singleton] at h
    subst node
    exact List.infix_refl _
  | succ t ih =>
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (List.take_prefix _ p).isInfix.trans (ih hp)
    · exact (List.drop_suffix _ p).isInfix.trans (ih hp)

/-- A slice of consecutive addresses is the full consecutive range between its endpoints. -/
theorem exists_range'_of_infix {base d : ℕ} {part : List ℕ}
    (h : part.IsInfix (List.range' base d)) :
    ∃ off : ℕ, off + part.length ≤ d ∧ part = List.range' (base + off) part.length := by
  obtain ⟨pre, post, h⟩ := h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_range'] at hlen
  refine ⟨pre.length, by omega, ?_⟩
  have he := congrArg (fun l : List ℕ => (l.drop pre.length).take part.length) h
  simpa only [List.append_assoc, List.drop_left, List.take_left, List.drop_range',
    Nat.mul_one, List.take_range'_of_length_ge (show d - pre.length ≥ part.length by omega)] using he

theorem finRange_map_val (d : ℕ) : (List.finRange d).map Fin.val = List.range d := by
  apply List.ext_getElem <;> simp

/-- At every depth the addresses in a coprime-axis tree node form one contiguous interval. -/
theorem finRange_node_addresses {d t : ℕ} {node : List (Fin d)}
    (h : node ∈ level t (List.finRange d)) :
    ∃ start : ℕ, start + node.length ≤ d ∧ node.map Fin.val = List.range' start node.length := by
  have hh := List.IsInfix.map Fin.val (infix_of_mem_level h)
  rw [finRange_map_val, List.range_eq_range'] at hh
  simpa using exists_range'_of_infix hh

theorem level_map {β : Type*} (f : α → β) (t : ℕ) (xs : List α) :
    level t (xs.map f) = (level t xs).map (List.map f) := by
  induction t generalizing xs with
  | zero => simp [level]
  | succ t ih =>
    rw [level_succ_eq, level_succ_eq, List.map_append, ← ih, ← ih]
    simp [left, right]

theorem controls_map {β : Type*} (f : α → β) (t : ℕ) (xs : List α) :
    controls t (xs.map f) = (controls t xs).map f := by
  simp [controls, level_map, List.map_flatMap, List.flatMap_map, left]

/-- All target blocks operate on pairwise disjoint axes, and every control axis
is outside their union. -/
theorem controls_disjoint_targets (t : ℕ) {xs : List α} (hx : xs.Nodup) :
    (controls t xs).Disjoint ((level t xs).flatMap right) ∧
      ((level t xs).map right).Pairwise List.Disjoint := by
  have partition (nodes : List (List α)) :
      (nodes.flatMap left ++ nodes.flatMap right).Perm nodes.flatten := by
    induction nodes with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons, List.flatten_cons, List.append_assoc]
      have hs := (List.perm_append_comm_assoc (ls.flatMap left) (right l)
        (ls.flatMap right)).append_left (left l)
      apply hs.trans
      rw [← List.append_assoc, append_halves]
      exact ih.append_left l
  obtain ⟨_, hright, hdisj⟩ := List.nodup_append'.mp
    ((partition (level t xs)).nodup_iff.mpr (by simpa using hx))
  refine ⟨hdisj, List.nodup_flatten.mp ?_ |>.2⟩
  simpa only [← List.flatMap_def] using hright

end CRTTree

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Embed the occupied product box into the product of padded axes. -/
noncomputable def occupied (x : ∀ i, A i) (i : ι) : A i ⊕ B i := .inl (x i)

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lexicographic tape addresses for the padded residue tensor

Axis zero varies fastest. Encoding a valid coordinate places its residue before
the padded tail. The inverse extracts the coordinate's contiguous bit field by a
division and a reduction modulo the axis's power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)}
  {k l : ℕ}

/-- Bit offset of the low end of a field. -/
noncomputable def offset (i : Fin box.length) : ℕ := ∑ j : Fin i.val, (box.get (Fin.castLE i.isLt.le j)).1

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddressOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Occupied tape addresses are traversed in mixed-radix order

Widen each axis digit from its actual cyclic range to its padded dyadic range.
This preserves the ordering of the mixed-radix rank. Thus a streaming filter
testing axis validity visits the digits in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

/-- Extend each mixed-radix digit to the larger radix with the same value;
the higher digits are decoded by successive quotient operations. -/
noncomputable def widenRank : (d : ℕ) → (Fin d → ℕ) → (Fin d → ℕ) → ℕ → ℕ
  | 0, _, _, x => x
  | d+1, a, b, x => x % a 0 + b 0 * widenRank d (fun i => a i.succ) (fun i => b i.succ) (x / a 0)

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Delimited input and fixed-width output for the schoolbook candidate

The commands operate on register zero. A Boolean pair enters in raw tape order
with a single separator. The length of each input is preserved by encoding, so
the same command handles every leading-zero pattern.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook
open IntegerMultiplication IntegerMultiplication.Code

/-- A raw stream on register zero and empty stacks on every other register. -/
noncomputable def raw (s : List Ltr) : Reg Ltr := fun i => if i = 0 then s else []

@[simp] theorem raw_zero (s : List Ltr) : raw s 0 = s := rfl

theorem letters_pile_empty (t : Tree) :
    letters (pile 0 t (fun _ => [])) = raw t.spell := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [letters, raw]
  · simp [letters, raw, hi]

open _root_.OAI.Computability.IntegerMultiplication.Interface (outList)

/-- P192's fixed program that removes list constructors from the MSF output. -/
noncomputable def unloadCmd : Cmd := .tie outList

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

namespace Space.BoundedTask

open IntegerMultiplication IntegerMultiplication.Code

/-- Both serialized boundaries are charged to the original space budget. -/
theorem endpointSize {X : Type*} {time space : X → ℕ} {q r : X → Tree}
    (task : BoundedTask time space q r) :
    ∃ C : ℕ, ∀ x, max (q x).count (r x).count ≤ C * (space x+1) := by
  obtain ⟨_,C,h⟩ := task
  refine ⟨C, fun x => ?_⟩
  obtain ⟨_,_,run⟩ := h x [] (fun _ => []) 0 (by intro j; rfl)
  have a := run.start 0
  have b := run.finish 0
  simp only [Schoolbook.letters_pile_empty, Schoolbook.raw_zero, Tree.spell_length, Nat.zero_add]
    at a b
  exact max_le a b

end Space.BoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionBoundedMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Peak space of framed record maps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication Code

theorem size_reverse {α : Type*} [Codec α] (s : List α) : size s.reverse = size s := by
  rw [← costSum_le_length_size, ← costSum_le_length_size s]
  simp [costSum]

theorem map_take_le {α β : Type*} [Codec β] (s : List α) (f : α → β) (j : ℕ) :
    size ((s.take j).map f) ≤ size (s.map f) := by
  have eq := size_append_right ((s.take j).map f) ((s.drop j).map f)
  rw [← List.map_append, List.take_append_drop] at eq
  have := size_pos ((s.drop j).map f)
  omega

theorem map_range_getD {α : Type*} [Inhabited α] (s : List α) :
    (List.range s.length).map (fun j => s[j]?.getD default) = s := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [h₂]

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and scratch radius for a short-word call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortWord

/-- Clock for one call on a pair of positive, equal-width words. -/
noncomputable def clock (k : ℕ) : ℕ := k * max 1 (Nat.clog 2 k)

end ShortWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeated invocation of compiled schoolbook passes

Three fixed commands share the compiler's tapes and return stack. At the end of
the initialization and each digit pass, two stack transitions inspect the list
in the first field of the encoded state. They restore its enclosing pair marker
before starting the next command.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication IntegerMultiplication.Code

namespace Schoolbook.Dispatch

structure Programs where
  load : Cmd
  step : Cmd
  emit : Cmd

namespace Programs

noncomputable def area (p : Programs) : List (Prog.Loc Ltr) :=
  Prog.sites [] p.load ++ Prog.sites [] p.step ++ Prog.sites [] p.emit

variable (p : Programs)

noncomputable instance instFinitePtrLtrArea : Finite (Prog.Ptr p.area) := by
  classical
  exact (Fintype.subtype p.area.toFinset (by simp)).finite

noncomputable instance instFiniteIdxLtrArea : Finite (Prog.Idx p.area) := by
  classical
  exact (Fintype.subtype (Prog.used p.area).toFinset (by simp)).finite

noncomputable def output : Prog.Ix p.area := some ⟨0, by simp [Prog.used]⟩

theorem good_load : Prog.Good p.area [] p.load := by
  intro l hl
  simp [area, hl]

theorem good_step : Prog.Good p.area [] p.step := by
  intro l hl
  simp [area, hl]

theorem good_emit : Prog.Good p.area [] p.emit := by
  intro l hl
  simp [area, hl]

noncomputable def entry (c : Cmd) (h : Prog.Good p.area [] c) : Prog.Pc p.area :=
  some ⟨([], c), h (Prog.sites_self _ _)⟩

noncomputable abbrev Control := Option (Bool × Prog.Pc p.area)
noncomputable abbrev Config := SM.Config (Prog.Sym p.area) p.Control (Prog.Ix p.area)

noncomputable def wrap (last : Bool) (x : SM.Config (Prog.Sym p.area) (Prog.Pc p.area) (Prog.Ix p.area)) :
    p.Config := ⟨some (last, x.pc), x.stack⟩

/-- Dispatch control `none` reads the remaining list after the opening pair
marker was popped. In `some (last,q)` the underlying compiler runs at `q`. -/
noncomputable def rule : SM.Rule (Prog.Sym p.area) p.Control (Prog.Ix p.area) := by
  classical
  exact fun pc stk => match pc with
    | some (last, q) =>
      match Prog.compile p.area q stk with
      | some (q', acts) => some (some (last, q'), acts)
      | none => if last then none else
          some (none, Function.update (fun _ => .skip) p.output .pop)
    | none =>
      let acts := Function.update (fun (_ : Prog.Ix p.area) => SM.Action.skip)
        p.output (.push (Sum.inl Ltr.node))
      match stk p.output with
      | some (.inl .node) => some (some (false, entry p p.step (good_step p)), acts)
      | some (.inl (.bit false)) => some (some (true, entry p p.emit (good_emit p)), acts)
      | _ => none

noncomputable def initial (r : Reg Ltr) : p.Config :=
  wrap p false (Prog.machine p.area (entry p p.load (good_load p)) r [])

noncomputable def ready (r : Reg Ltr) : p.Config :=
  wrap p false (Prog.machine p.area none r [])

noncomputable def done (r : Reg Ltr) : p.Config :=
  wrap p true (Prog.machine p.area none r [])

theorem lift_one (last : Bool) {x y} (h : SM.advance (Prog.compile p.area) x = some y) :
    SM.advance p.rule (wrap p last x) = some (wrap p last y) := by
  classical
  cases hc : Prog.compile p.area x.pc (SM.tops x) with
  | none => simp [SM.advance, hc] at h
  | some qt =>
    obtain ⟨q, acts⟩ := qt
    simp only [SM.advance, hc, Option.map_some, Option.some.injEq] at h
    subst y
    change (match Prog.compile p.area x.pc (SM.tops x) with
      | some (q', acts) => some (some (last, q'), acts)
      | none => _).map _ = _
    rw [hc]
    rfl

theorem lift_run (last : Bool) {x y t} (h : Trace (SM.advance (Prog.compile p.area)) x t y) :
    Trace (SM.advance p.rule) (wrap p last x) t (wrap p last y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (lift_one p last h) ih

noncomputable def opened (r : Reg Ltr) : p.Config := by
  classical
  exact ⟨none, Function.update (p.ready r).stack p.output ((p.ready r).stack p.output).tail⟩

theorem open_step (r : Reg Ltr) :
    SM.advance p.rule (p.ready r) = some (opened p r) := by
  classical
  change some (SM.perform _ (_, _)) = some _
  congr 1
  change SM.Config.mk _ _ = SM.Config.mk _ _
  rw [SM.Config.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext i
  by_cases hi : i = p.output
  · subst i
    simp [SM.Action.perform]
  · simp [SM.Action.perform, Function.update_of_ne hi]

theorem restore (r : Reg Ltr) (marker : (r 0).head? = some Ltr.node) :
    (SM.perform (opened p r)
      (some (true, none), Function.update (fun (_ : Prog.Ix p.area) => SM.Action.skip)
        p.output (.push (Sum.inl Ltr.node)))).stack = (p.ready r).stack := by
  classical
  funext i
  by_cases hi : i = p.output
  · subst i
    simp only [SM.perform, Function.update_self, SM.Action.perform, opened, ready, wrap,
      Prog.machine, output]
    cases h : r 0 with
    | nil => simp [h] at marker
    | cons a s => simpa [h] using marker.symm
  · simp [SM.perform, Function.update_of_ne hi, SM.Action.perform, opened]

theorem top_open (r : Reg Ltr) :
    SM.tops (opened p r) p.output = ((r 0)[1]?).map Sum.inl := by
  classical
  simp only [SM.tops, opened, Function.update_self, ready, wrap, Prog.machine, output]
  cases h : r 0 with
  | nil => rfl
  | cons a s => cases s <;> rfl

theorem halt (r : Reg Ltr) : SM.advance p.rule (p.done r) = none := rfl

noncomputable def start : p.Control := (p.initial (raw [])).pc

theorem initial_origin (s : List Ltr) :
    p.initial (raw s) = SM.origin p.start p.output (s.map Sum.inl) := by
  classical
  change SM.Config.mk _ _ = SM.Config.mk _ _
  rw [SM.Config.mk.injEq]
  refine ⟨rfl, funext fun i => ?_⟩
  cases i with
  | none => rfl
  | some j =>
    change ((raw s) j.val).map Sum.inl = if some j = p.output then _ else []
    by_cases h : j.val = 0
    · have eq : some j = p.output := congrArg some (Subtype.ext h)
      simp [h, eq]
    · have ne : some j ≠ p.output := fun e => h (congrArg Subtype.val (Option.some.inj e))
      simp [raw, h, ne]

theorem done_output (s : List Ltr) : (p.done (raw s)).stack p.output = s.map Sum.inl := rfl

theorem initial_height (s : List Ltr) (i : Prog.Ix p.area) :
    ((p.initial (raw s)).stack i).length ≤ s.length := by
  classical
  rw [initial_origin]
  simp only [SM.origin]
  split <;> simp

theorem ready_height (s : List Ltr) (i : Prog.Ix p.area) :
    ((p.ready (raw s)).stack i).length ≤ s.length := p.initial_height s i

end Programs
end Schoolbook.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data packets and resource accounting for a fixed multiplication candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint Space

theorem array_volume {n : ℕ} (hn : 2 ≤ n) : (capacity n+1)*(addressBits n+1) ≤ 192*n := by
  have hk : 1 ≤ addressBits n := by have := width_pos hn; have := width_le_twice_addressBits hn; omega
  have hN : 1 ≤ capacity n := Nat.two_pow_pos _
  calc
    _ ≤ (2*capacity n)*(2*addressBits n) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*(capacity n*addressBits n) := by ring
    _ ≤ _ := by have := (packed_volume hn).2; omega

end FixedCandidate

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

/-- A total finite-certificate search gives one computable selector. The cost
of finding the first passing certificate can depend arbitrarily on the index. -/
theorem first_certificate (test : ℕ → ℕ → Bool) (ht : Computable₂ test)
    (exists_valid : ∀ i, ∃ k, test i k = true) :
    ∃ select : ℕ → ℕ, Computable select ∧
      ∀ i, test i (select i) = true ∧ ∀ k < select i, test i k = false := by
  let search (i : ℕ) := Nat.rfind (fun k => Part.some (test i k))
  have dom (i : ℕ) : (search i).Dom := by
    obtain ⟨k,hk⟩ := exists_valid i
    obtain ⟨v,hv,_⟩ := Nat.rfind_min' hk
    exact hv.1
  let select (i : ℕ) := (search i).get (dom i)
  have ans (i : ℕ) : select i ∈ search i := Part.get_mem _
  have proc : Partrec search := Partrec.rfind (p := fun i k => Part.some (test i k)) ht
  refine ⟨select, proc.of_eq (fun i => Part.eq_some_iff.mpr (ans i)), fun i => ?_⟩
  exact ⟨(Part.mem_some_iff.mp (Nat.rfind_spec (ans i))).symm,
    fun k hk => (Part.mem_some_iff.mp (Nat.rfind_min (ans i) hk)).symm⟩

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

theorem primrecNatPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  let step := fun a : ℕ => fun p : ℕ × ℕ => p.2*a
  have recursive : Primrec₂ step := (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  exact (Primrec.nat_rec (Primrec.const 1) recursive).of_eq (fun a n => by
    induction n with
    | zero => rfl
    | succ n ih => simpa [step,pow_succ] using congrArg (·*a) ih)

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableDyadic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev Code := (ℕ × ℕ) × ℕ

noncomputable def value (x : Code) : ℚ := ((x.1.1 : ℚ) - x.1.2) / 2^x.2

noncomputable def zero : Code := ((0,0),0)
noncomputable def one : Code := ((1,0),0)
noncomputable def half : Code := ((1,0),1)
noncomputable def negHalf : Code := ((0,1),1)

noncomputable def add (x y : Code) : Code :=
  ((x.1.1 * 2^y.2 + y.1.1 * 2^x.2, x.1.2 * 2^y.2 + y.1.2 * 2^x.2), x.2 + y.2)

noncomputable def mul (x y : Code) : Code :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2, x.1.1 * y.1.2 + x.1.2 * y.1.1), x.2 + y.2)

noncomputable def equal (x y : Code) : Bool :=
  decide (x.1.1 * 2^y.2 + y.1.2 * 2^x.2 = y.1.1 * 2^x.2 + x.1.2 * 2^y.2)

noncomputable def sum (xs : List Code) : Code := xs.foldr add zero

theorem pos {α : Type*} [Primcodable α] {f : α → Code} (hf : Primrec f) :
    Primrec fun t => (f t).1.1 := Primrec.fst.comp (Primrec.fst.comp hf)

theorem minus {α : Type*} [Primcodable α] {f : α → Code} (hf : Primrec f) :
    Primrec fun t => (f t).1.2 := Primrec.snd.comp (Primrec.fst.comp hf)

theorem exponent {α : Type*} [Primcodable α] {f : α → Code} (hf : Primrec f) :
    Primrec fun t => (f t).2 := Primrec.snd.comp hf

theorem denom {α : Type*} [Primcodable α] {f : α → Code} (hf : Primrec f) :
    Primrec fun t => 2^(f t).2 := Generator.primrecNatPow.comp (.const 2) (exponent hf)

theorem primrec_add : Primrec₂ add :=
  ((Primrec.nat_add.comp (Primrec.nat_mul.comp (pos .fst) (denom .snd))
    (Primrec.nat_mul.comp (pos .snd) (denom .fst))).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (minus .fst) (denom .snd))
    (Primrec.nat_mul.comp (minus .snd) (denom .fst)))).pair
    (Primrec.nat_add.comp (exponent .fst) (exponent .snd))

theorem primrec_mul : Primrec₂ mul :=
  ((Primrec.nat_add.comp (Primrec.nat_mul.comp (pos .fst) (pos .snd))
    (Primrec.nat_mul.comp (minus .fst) (minus .snd))).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pos .fst) (minus .snd))
    (Primrec.nat_mul.comp (minus .fst) (pos .snd)))).pair
    (Primrec.nat_add.comp (exponent .fst) (exponent .snd))

theorem primrec_sum : Primrec sum :=
  Primrec.list_foldr .id (.const zero) (primrec_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

@[simp] theorem value_zero : value zero = 0 := by norm_num [value, zero]
@[simp] theorem value_one : value one = 1 := by norm_num [value, one]
@[simp] theorem value_half : value half = 1/2 := by norm_num [value, half]
@[simp] theorem value_negHalf : value negHalf = -(1/2) := by norm_num [value, negHalf]

@[simp] theorem value_add (x y : Code) : value (add x y) = value x + value y := by
  simp only [add, value, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp
  ring

@[simp] theorem value_mul (x y : Code) : value (mul x y) = value x * value y := by
  simp only [mul, value, Nat.cast_add, Nat.cast_mul, pow_add, div_mul_div_comm]
  ring

theorem equal_iff (x y : Code) : equal x y = true ↔ value x = value y := by
  simp only [equal, decide_eq_true_eq, value, div_eq_div_iff (by positivity : (2:ℚ)^x.2 ≠ 0)
    (by positivity : (2:ℚ)^y.2 ≠ 0)]
  have he : ((x.1.1 * 2^y.2 + y.1.2 * 2^x.2 : ℕ) : ℚ) = y.1.1 * 2^x.2 + x.1.2 * 2^y.2 ↔
      x.1.1 * 2^y.2 + y.1.2 * 2^x.2 = y.1.1 * 2^x.2 + x.1.2 * 2^y.2 := by norm_cast
  rw [← he]
  push_cast
  constructor <;> intro h <;> linarith only [h]

@[simp] theorem value_sum (xs : List Code) : value (sum xs) = (xs.map value).sum := by
  induction xs with
  | nil => exact value_zero
  | cons x xs ih => exact (value_add x (sum xs)).trans (congrArg (value x + ·) ih)

end KernelComputableDyadic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling binary column changes to XOR passes

A single program handles every number of columns and every choice of a bit inside a
slot. One instruction adds its source axis into its destination simultaneously in
all columns. The synthesis search depends only on the finite matrix. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelColumn

noncomputable abbrev BinaryMatrix (A : ℕ) := Matrix (Fin A) (Fin A) (ZMod 2)
noncomputable abbrev Address (A f K : ℕ) := Fin A → Fin f → Fin K → ZMod 2

variable {A f K : ℕ}

/-- A repeated axis encodes a no-op, so every decoded word is reversible. -/
noncomputable def gateMatrix (g : Fin A × Fin A) : BinaryMatrix A :=
  if g.1 = g.2 then 1 else Matrix.transvection g.1 g.2 1

noncomputable def pass (g : Fin A × Fin A) (offset : Fin K) (x : Address A f K) : Address A f K :=
  fun a c t => if g.1 ≠ g.2 ∧ a = g.1 ∧ t = offset then x a c t + x g.2 c t else x a c t

theorem pass_at (g : Fin A × Fin A) (offset : Fin K) (x : Address A f K) (c : Fin f) :
    (fun a => pass g offset x a c offset) =
      (gateMatrix g).mulVec (fun a => x a c offset) := by
  by_cases h : g.1 = g.2
  · simp [gateMatrix, pass, h]
  · funext a
    simp only [gateMatrix, h, ↓reduceIte, Matrix.transvection, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.single_mulVec, one_mul, Pi.add_apply]
    by_cases ha : a = g.1
    · simp [pass, h, ha]
    · simp [pass, h, ha]

end KernelColumn

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive-recursive dense dyadic matrix tables

Entries are numbered row by row. The tabulator and the consumer take their
dimensions as inputs, so the same computation handles all bank and address
sizes appearing in a finite template certificate. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableMatrix

noncomputable abbrev Scalar := KernelComputableDyadic.Code
noncomputable abbrev Table := List Scalar

/-- Read a row and column in the supplied row-major storage. -/
noncomputable def entry (cols : ℕ) (t : Table) (r c : ℕ) : Scalar :=
  t.getD (r*cols+c) KernelComputableDyadic.zero

/-- Materialize all entries in order, including the empty rectangular cases. -/
noncomputable def make (rows cols : ℕ) (f : ℕ → ℕ → Scalar) : Table :=
  (List.range (rows*cols)).map (fun k => f (k/cols) (k%cols))

@[simp] theorem make_length (rows cols : ℕ) (f : ℕ → ℕ → Scalar) :
    (make rows cols f).length = rows*cols := by simp [make]

theorem entry_make {rows cols r c : ℕ} (f : ℕ → ℕ → Scalar) (hr : r < rows) (hc : c < cols) :
    entry cols (make rows cols f) r c = f r c := by
  have hidx : r*cols+c < rows*cols := by
    calc
      r*cols+c < (r+1)*cols := by simpa only [Nat.succ_mul] using Nat.add_lt_add_left hc (r*cols)
      _ ≤ _ := Nat.mul_le_mul_right cols hr
  rw [entry, List.getD_eq_getElem _ _ (by simpa using hidx)]
  simp [make, Nat.mod_eq_of_lt hc]
  rw [Nat.mul_comm r cols, Nat.mul_add_div (by omega : 0 < cols), Nat.div_eq_of_lt hc, Nat.add_zero]

/-- Interpret a rectangular table using the row and column address enumerations. -/
noncomputable def Represents {O I : Type*} (cols : ℕ) (out : O → ℕ) (inp : I → ℕ) (t : Table)
    (M : Matrix O I ℚ) : Prop :=
  ∀ i j, KernelComputableDyadic.value (entry cols t (out i) (inp j)) = M i j

noncomputable def bankIndex {r n : ℕ} {X : Type*} (addr : X → Fin n) (p : Fin r × X) : ℕ :=
  p.1.val*n + (addr p.2).val

variable {α : Type*} [Primcodable α]

theorem primrec_entry {cols r c : α → ℕ} {t : α → Table}
    (hcols : Primrec cols) (ht : Primrec t) (hr : Primrec r) (hc : Primrec c) :
    Primrec fun a => entry (cols a) (t a) (r a) (c a) :=
  (Primrec.list_getD KernelComputableDyadic.zero).comp ht
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hr hcols) hc)

theorem primrec_make {rows cols : α → ℕ} {f : α → ℕ → ℕ → Scalar}
    (hr : Primrec rows) (hc : Primrec cols)
    (hf : Primrec fun p : α × ℕ × ℕ => f p.1 p.2.1 p.2.2) :
    Primrec fun a => make (rows a) (cols a) (f a) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hr hc))
    (hf.comp (Primrec.fst.pair ((Primrec.nat_div.comp Primrec.snd (hc.comp Primrec.fst)).pair
      (Primrec.nat_mod.comp Primrec.snd (hc.comp Primrec.fst))))).to₂

end KernelComputableMatrix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic addresses for a uniform binary template checker

Letters are base-four vectors, one digit for each axis and two binary
coordinates per digit. Address words are written in base four to the arity,
least significant column first.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableAddress
open Finset

noncomputable def packSig (q : ℕ) : (Fin q → ZMod 2) ≃ Fin (2^q) := finFunctionFinEquiv

noncomputable def digit (base z i : ℕ) : ℕ := z / base ^ i % base

noncomputable def letter (A z c : ℕ) : ℕ := digit (4^A) z c

noncomputable def pairAt (t a : ℕ) : ℕ := digit 4 t a

noncomputable def bitAt (t a j : ℕ) : ℕ := digit 2 (pairAt t a) j

theorem digit_equiv {m n : ℕ} (v : Fin n → Fin m) (k : Fin n) :
    digit m (finFunctionFinEquiv v).val k.val = (v k).val :=
  congrArg (fun f : Fin n → Fin m => (f k).val) (finFunctionFinEquiv.symm_apply_apply v)

theorem digit_packSig {q : ℕ} (x : Fin q → ZMod 2) (j : Fin q) :
    digit 2 (packSig q x).val j.val = (x j).val := digit_equiv _ _

variable {X : Type*} [Primcodable X]

theorem primrec_pow {b n : X → ℕ} (hb : Primrec b) (hn : Primrec n) :
    Primrec (fun x => b x ^ n x) := by
  let step (x : X) (s : ℕ × ℕ) := s.2 * b x
  have hs : Primrec₂ step := (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (hb.comp Primrec.fst)).to₂
  refine (Primrec.nat_rec' hn (Primrec.const 1) hs).of_eq fun x => ?_
  generalize n x = k
  induction k with
  | zero => simp
  | succ k ih => simp [step, ih, pow_succ]

theorem primrec_digit {b z i : X → ℕ} (hb : Primrec b) (hz : Primrec z) (hi : Primrec i) :
    Primrec (fun x => digit (b x) (z x) (i x)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hz (primrec_pow hb hi)) hb

theorem primrec_letter {a z c : X → ℕ} (ha : Primrec a) (hz : Primrec z) (hc : Primrec c) :
    Primrec (fun x => letter (a x) (z x) (c x)) :=
  primrec_digit (primrec_pow (Primrec.const 4) ha) hz hc

theorem primrec_pairAt {t a : X → ℕ} (ht : Primrec t) (ha : Primrec a) :
    Primrec (fun x => pairAt (t x) (a x)) := primrec_digit (Primrec.const 4) ht ha

theorem primrec_bitAt {t a j : X → ℕ} (ht : Primrec t) (ha : Primrec a) (hj : Primrec j) :
    Primrec (fun x => bitAt (t x) (a x) (j x)) := primrec_digit (Primrec.const 2) (primrec_pairAt ht ha) hj

theorem primrec_rangeSum {n : X → ℕ} {f : X → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => ∑ i ∈ range (n x), f x i) := by
  let step (x : X) (s : ℕ × ℕ) := s.2 + f x s.1
  have hs : Primrec₂ step :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine (Primrec.nat_rec' hn (Primrec.const 0) hs).of_eq fun x => ?_
  generalize n x = k
  induction k with
  | zero => simp
  | succ k ih => simp [step, ih, sum_range_succ]

end KernelComputableAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableSelector
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive evaluation of binary parity-table passes

A column selects a natural-number mask. The parity of a fixed position in
these masks gives one bit of the index for the coefficient table. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableSelector

open KernelComputableAddress Finset
open KernelComputableDyadic (Code)

noncomputable def parity (A h : ℕ) (masks : List ℕ) (x j : ℕ) : ℕ :=
  (∑ c ∈ range h, digit 2 (masks.getD (letter A x c) 0) j) % 2

noncomputable def index (A h q : ℕ) (masks : List ℕ) (x : ℕ) : ℕ :=
  ∑ j ∈ range q, parity A h masks x j * 2^j

variable {X : Type*} [Primcodable X]

theorem primrec_parity {A h x j : X → ℕ} {masks : X → List ℕ}
    (hA : Primrec A) (hh : Primrec h) (hM : Primrec masks) (hx : Primrec x) (hj : Primrec j) :
    Primrec fun u => parity (A u) (h u) (masks u) (x u) (j u) :=
  Primrec.nat_mod.comp (primrec_rangeSum hh ((primrec_digit (Primrec.const 2)
    ((Primrec.list_getD 0).comp (hM.comp Primrec.fst)
      (primrec_letter (hA.comp Primrec.fst) (hx.comp Primrec.fst) Primrec.snd))
    (hj.comp Primrec.fst)).to₂)) (Primrec.const 2)

theorem primrec_index {A h q x : X → ℕ} {masks : X → List ℕ}
    (hA : Primrec A) (hh : Primrec h) (hq : Primrec q) (hM : Primrec masks) (hx : Primrec x) :
    Primrec fun u => index (A u) (h u) (q u) (masks u) (x u) :=
  primrec_rangeSum hq (Primrec.nat_mul.comp
    (primrec_parity (hA.comp Primrec.fst) (hh.comp Primrec.fst) (hM.comp Primrec.fst)
      (hx.comp Primrec.fst) Primrec.snd) (primrec_pow (Primrec.const 2) Primrec.snd)).to₂

end KernelComputableSelector

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite rational word checks

A word of length `k` is enumerated as its `k` letters. The cutoff is strict,
so cutoff zero performs no comparisons. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv

variable {γ : Type*} [Fintype γ]

/-- Compare the two evaluations on every word shorter than `d`. -/
noncomputable def equalBelow (d : ℕ) (x y : List γ → ℚ) : Bool :=
  decide (∀ k : Fin d, ∀ a : Fin k.val → γ, x (List.ofFn a) = y (List.ofFn a))

theorem equalBelow_iff (d : ℕ) (x y : List γ → ℚ) :
    equalBelow d x y = true ↔ ∀ w : List γ, w.length < d → x w = y w := by
  simp only [equalBelow, decide_eq_true_eq]
  constructor
  · intro h w hw
    simpa using h ⟨w.length, hw⟩ w.get
  · intro h k a
    apply h
    simp

end KernelAutomatonEquiv

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonEquiv
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite tests for rational column transfer matrices

Each address column gives one letter. The same fixed matrices apply at
every width. Vanishing on all words shorter than the state dimension
certifies vanishing on every word, including the empty word. Comparing two
such computations uses the sum of their state dimensions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv

open Matrix
open scoped Matrix

section Reachable

variable {γ V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def walk (step : γ → Module.End ℚ V) (v : V) : List γ → V
  | [] => v
  | a :: w => step a (walk step v w)

noncomputable def reach (step : γ → Module.End ℚ V) (v : V) (n : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ {x | ∃ w : List γ, w.length < n ∧ walk step v w = x}

theorem reach_mono (step : γ → Module.End ℚ V) (v : V) :
    Monotone (reach step v) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨w,hw,rfl⟩
  exact ⟨w,lt_of_lt_of_le hw hij,rfl⟩

theorem step_reach (step : γ → Module.End ℚ V) (v : V) (n : ℕ) (a : γ) :
    (reach step v n).map (step a) ≤ reach step v (n+1) := by
  apply (Submodule.map_span_le _ _ _).mpr
  rintro x ⟨w,hw,rfl⟩
  exact Submodule.subset_span ⟨a::w, by simpa using hw, rfl⟩

theorem walk_mem_stable (step : γ → Module.End ℚ V) (v : V) {n : ℕ}
    (h : reach step v n = reach step v (n+1)) (w : List γ) :
    walk step v w ∈ reach step v n := by
  induction w with
  | nil =>
    rw [h]
    exact Submodule.subset_span ⟨[], Nat.zero_lt_succ _, rfl⟩
  | cons a w ih =>
    rw [h]
    exact step_reach step v n a ⟨_,ih,rfl⟩

theorem stable_by_dimension [FiniteDimensional ℚ V]
    (step : γ → Module.End ℚ V) (v : V) :
    ∃ n ≤ Module.finrank ℚ V, reach step v n = reach step v (n+1) := by
  by_contra! h
  let d := Module.finrank ℚ V
  have grow (n : ℕ) (hn : n ≤ d) :
      Module.finrank ℚ (reach step v n) < Module.finrank ℚ (reach step v (n+1)) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (reach_mono step v (Nat.le_succ n)) (h n hn))
  have lower (n : ℕ) (hn : n ≤ d+1) : n ≤ Module.finrank ℚ (reach step v n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      apply (ih (by omega)).trans_lt
      exact grow n (by omega)
  exact Nat.not_succ_le_self d ((lower (d+1) le_rfl).trans (Submodule.finrank_le _))

end Reachable

/-- Weight of a list of columns in a rational matrix representation. -/
noncomputable def weight {γ : Type*} {d : ℕ} (initial : Fin d → ℚ)
    (letter : γ → Matrix (Fin d) (Fin d) ℚ) (final : Fin d → ℚ) (w : List γ) : ℚ :=
  initial ⬝ᵥ ((w.map letter).prod *ᵥ final)

/-- A total boolean test for equality at every width, using only rational
arithmetic and bounded enumeration over the supplied finite alphabet. -/
noncomputable def equivalent {γ : Type*} [Fintype γ] {d e : ℕ}
    (u₁ : Fin d → ℚ) (L₁ : γ → Matrix (Fin d) (Fin d) ℚ) (v₁ : Fin d → ℚ)
    (u₂ : Fin e → ℚ) (L₂ : γ → Matrix (Fin e) (Fin e) ℚ) (v₂ : Fin e → ℚ) : Bool :=
  equalBelow (d+e) (weight u₁ L₁ v₁) (weight u₂ L₂ v₂)

end KernelAutomatonEquiv

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational transfer matrices for finite column alphabets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv

/-- An explicit finite linear representation of a rational series on words. -/
structure Series (γ : Type*) where
  dim : ℕ
  initial : Fin dim → ℚ
  letter : γ → Matrix (Fin dim) (Fin dim) ℚ
  final : Fin dim → ℚ

namespace Series

/-- Evaluate the initial and final weights around the ordered product. -/
noncomputable def eval {γ : Type*} (P : Series γ) (w : List γ) : ℚ := weight P.initial P.letter P.final w

/-- Compare all coefficients, at all word lengths. -/
noncomputable def same {γ : Type*} [Fintype γ] (P Q : Series γ) : Bool :=
  equivalent P.initial P.letter P.final Q.initial Q.letter Q.final

end Series
end KernelAutomatonEquiv

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonAdd
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Elementary rational word series

Relabeling allows transfer matrices to use the natural finite index type of
a construction. Independent evaluations can be combined by a block diagonal
direct sum. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv.Series

open Matrix
open scoped Matrix

variable {γ ι : Type*} {d : ℕ}

/-- A representation on an explicitly enumerated finite state set. -/
noncomputable def ofEquiv (e : ι ≃ Fin d) (u : ι → ℚ) (L : γ → Matrix ι ι ℚ)
    (v : ι → ℚ) : Series γ where
  dim := d
  initial := u ∘ e.symm
  letter a := (L a).submatrix e.symm e.symm
  final := v ∘ e.symm

/-- Add the two series on disjoint sets of states. -/
noncomputable def add (P Q : Series γ) : Series γ :=
  ofEquiv finSumFinEquiv (Sum.elim P.initial Q.initial)
    (fun a => Matrix.fromBlocks (P.letter a) 0 0 (Q.letter a)) (Sum.elim P.final Q.final)

/-- Multiply the initial row by a rational scalar. -/
noncomputable def scale (c : ℚ) (P : Series γ) : Series γ := {P with initial := c • P.initial}

/-- Select the `(i,j)` entry of every transition product. -/
noncomputable def entry (L : γ → Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) : Series γ :=
  ⟨d, Pi.single i 1, L, Pi.single j 1⟩

/-- Multiply one scalar weight per letter, including the empty product. -/
noncomputable def letterProduct (c : γ → ℚ) : Series γ :=
  entry (fun a => Matrix.scalar (Fin 1) (c a)) 0 0

/-- A series with the same value on all words. -/
noncomputable def constant (c : ℚ) : Series γ := scale c (letterProduct fun _ => 1)

end KernelAutomatonEquiv.Series

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Output and input addresses read in parallel, most significant column first. -/
noncomputable def columns {f : ℕ} (x : Fin f → O) (z : Fin f → I) : List (O × I) :=
  List.ofFn (fun c => (x c,z c))

/-- Per-column contraction over the middle letter. -/
noncomputable def contract (A : Series (O × J)) (B : Series (J × I)) (xz : O × I) :
    Matrix (Fin A.dim × Fin B.dim) (Fin A.dim × Fin B.dim) ℚ :=
  ∑ j : J, A.letter (xz.1,j) ⊗ₖ B.letter (j,xz.2)

noncomputable def tensorVec {S T : Type*} (u : S → ℚ) (v : T → ℚ) : S × T → ℚ :=
  fun q => u q.1 * v q.2

/-- Serial composition as a finite weighted word automaton. -/
noncomputable def compose (A : Series (O × J)) (B : Series (J × I)) : Series (O × I) :=
  ofEquiv finProdFinEquiv (tensorVec A.initial B.initial) (contract A B)
    (tensorVec A.final B.final)

end KernelAutomatonEquiv.Series

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def encodeState (q : ℕ) : (Fin q → ZMod 2) ≃ Fin (2^q) :=
  finFunctionFinEquiv

noncomputable def nextMatrix (tests : X → Fin q → ZMod 2) (pair : X × X) :
    Matrix (Fin (2^q)) (Fin (2^q)) ℚ :=
  fun i j => if pair.1 = pair.2 ∧
    j = encodeState q ((encodeState q).symm i + tests pair.2) then 1 else 0

/-- A selector on whole addresses, with all exponent bits accumulated in a finite state. -/
noncomputable def phaseSeries (tests : X → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → ℚ) :
    Series (X × X) where
  dim := 2^q
  initial i := if i = encodeState q 0 then 1 else 0
  letter := nextMatrix tests
  final i := table ((encodeState q).symm i)

end KernelAutomatonEquiv

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCertificate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deciding template correctness simultaneously at every even child width

A template entry is a rational transfer-matrix series on pairs of columns.
A child call contributes its exact normalized rational Walsh kernel. Composing
two banks contracts both the finite intermediate row number and the whole
intermediate address. The finite-dimensional word test verifies these series
against every entry of the target.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open KernelAutomatonEquiv Matrix Finset

namespace Plan

noncomputable def sumSeries {γ : Type*} {j : ℕ} (T : Fin j → Series γ) : Series γ :=
  (List.ofFn T).foldr Series.add (Series.constant 0)

noncomputable def push {X : Type*} [DecidableEq X] (g : X → X) : Series (X × X) :=
  Series.letterProduct (fun ⟨y,x⟩ => if y = g x then 1 else 0)

end Plan

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive stack syntax for a finite pass description

An instruction stores its tag, natural operands and dyadic coefficients.
The two binary constructors consume the top two entries on the parse stack.
The list is in prefix order and is read from right to left.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open KernelComputableDyadic

noncomputable abbrev Op := ℕ × List ℕ × List Code

noncomputable def arg (op : Op) (k : ℕ) : ℕ := op.2.1.getD k 0

theorem primrec_arg : Primrec₂ arg :=
  (Primrec.list_getD 0).comp ((Primrec.fst.comp Primrec.snd).comp Primrec.fst) Primrec.snd

structure Algebra (σ : Type*) where
  empty : σ
  leaf : Op → σ
  seq : σ → σ → σ
  parallel : σ → σ → σ

noncomputable def Algebra.step {σ : Type*} (a : Algebra σ) (op : Op) (stack : List σ) : List σ :=
  let l := stack.getD 0 a.empty
  let r := stack.getD 1 a.empty
  if op.1 = 4 then a.seq l r :: stack.drop 2
  else if op.1 = 5 then a.parallel l r :: stack.drop 2
  else a.leaf op :: stack

noncomputable def Algebra.parse {σ : Type*} (a : Algebra σ) (ops : List Op) : σ :=
  (ops.foldr a.step []).getD 0 a.empty

theorem foldr_map {σ τ : Type*} {a : Algebra σ} {b : Algebra τ} (f : σ → τ)
    (h₀ : f a.empty = b.empty) (h₁ : ∀ k, f (a.leaf k) = b.leaf k)
    (h₂ : ∀ l r, f (a.seq l r) = b.seq (f l) (f r))
    (h₃ : ∀ l r, f (a.parallel l r) = b.parallel (f l) (f r))
    (ops : List Op) (s : List σ) :
    (ops.foldr a.step s).map f = ops.foldr b.step (s.map f) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    generalize rest.foldr a.step s = stack
    by_cases h4 : op.1 = 4 <;> by_cases h5 : op.1 = 5 <;>
      cases stack with
      | nil => simp [Algebra.step, *]
      | cons x xs => cases xs <;> simp [Algebra.step, *]

theorem parse_map {σ τ : Type*} {a : Algebra σ} {b : Algebra τ} (f : σ → τ)
    (h₀ : f a.empty = b.empty) (h₁ : ∀ k, f (a.leaf k) = b.leaf k)
    (h₂ : ∀ l r, f (a.seq l r) = b.seq (f l) (f r))
    (h₃ : ∀ l r, f (a.parallel l r) = b.parallel (f l) (f r))
    (ops : List Op) : f (a.parse ops) = b.parse ops := by
  have he := foldr_map f h₀ h₁ h₂ h₃ ops []
  simp only [List.map_nil] at he
  rw [Algebra.parse, Algebra.parse, ← he, ← h₀]
  simp [List.getD, List.getElem?_map, Option.getD_map]

/-- A parameterized numerical stack interpreter has a primitive recursive
result as soon as its three finite operations do. -/
theorem primrec_parse {X σ : Type*} [Primcodable X] [Primcodable σ]
    (a : X → Algebra σ) (z : σ) (hz : ∀ x, (a x).empty = z)
    (h₁ : Primrec₂ fun x k => (a x).leaf k)
    (h₂ : Primrec₂ fun x (p : σ × σ) => (a x).seq p.1 p.2)
    (h₃ : Primrec₂ fun x (p : σ × σ) => (a x).parallel p.1 p.2)
    (ops : X → List Op) (ho : Primrec ops) : Primrec fun x => (a x).parse (ops x) := by
  let S := X × Op × List σ
  have hop : Primrec (fun v : S => v.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun v : S => v.2.2) := Primrec.snd.comp Primrec.snd
  have hd := (Primrec.list_drop (α := σ)).comp (Primrec.const 2) hs
  have hc := ((Primrec.list_getD z).comp hs (Primrec.const 0)).pair
    ((Primrec.list_getD z).comp hs (Primrec.const 1))
  have funLeaf := Primrec.list_cons.comp (h₁.comp Primrec.fst hop) hs
  have funSeq := Primrec.list_cons.comp (h₂.comp Primrec.fst hc) hd
  have funPar := Primrec.list_cons.comp (h₃.comp Primrec.fst hc) hd
  have htag : Primrec (fun v : S => v.2.1.1) := Primrec.fst.comp hop
  have step : Primrec₂ (fun x (v : Op × List σ) => (a x).step v.1 v.2) := by
    simpa only [Algebra.step, hz] using
      (Primrec.ite (Primrec.eq.comp htag (.const 4)) funSeq
        (Primrec.ite (Primrec.eq.comp htag (.const 5)) funPar funLeaf)).to₂
  simpa only [Algebra.parse, hz] using
    (Primrec.list_getD z).comp (Primrec.list_foldr ho (Primrec.const []) step) (Primrec.const 0)

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableShape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dimensions, child-call counts and finite validation bounds in the bytecode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

noncomputable abbrev Shape := (ℕ × ℕ) × ℕ × ℕ

namespace Shape

noncomputable def empty : Shape := ((0,0),0,1)

noncomputable def leaf (A : ℕ) (op : Op) : Shape :=
  if op.1 = 0 then ((arg op 0,arg op 1),0,1) else
  if op.1 = 1 then ((1,1),0,1) else
  if op.1 = 2 then ((1,1),0,2^(arg op 0)) else
  if op.1 = 3 then ((1,1),if arg op 0 < A then 1 else 0,1) else empty

noncomputable def seq (l r : Shape) : Shape :=
  if r.1.2 = l.1.1 then ((r.1.1,l.1.2),l.2.1+r.2.1,l.1.1*(l.2.2*r.2.2)+1) else empty

noncomputable def parallel (l r : Shape) : Shape :=
  ((l.1.1+r.1.1,l.1.2+r.1.2),l.2.1+r.2.1,max 1 (max l.2.2 r.2.2))

noncomputable def algebra (A : ℕ) : Algebra Shape := ⟨empty,leaf A,seq,parallel⟩

theorem primrec_leaf : Primrec₂ leaf := by
  have op : Primrec (fun p : ℕ × Op => p.2) := Primrec.snd
  have tag := Primrec.fst.comp op
  have a := primrec_arg.comp op (Primrec.const 0)
  have b := primrec_arg.comp op (Primrec.const 1)
  exact (Primrec.ite (Primrec.eq.comp tag (.const 0)) ((a.pair b).pair (.const (0,1)))
    (Primrec.ite (Primrec.eq.comp tag (.const 1)) (.const ((1,1),0,1))
      (Primrec.ite (Primrec.eq.comp tag (.const 2))
        ((Primrec.const (1,1)).pair ((Primrec.const 0).pair (Generator.primrecNatPow.comp (.const 2) a)))
        (Primrec.ite (Primrec.eq.comp tag (.const 3))
          ((Primrec.const (1,1)).pair
            ((Primrec.ite (Primrec.nat_lt.comp a Primrec.fst) (.const 1) (.const 0)).pair (.const 1)))
          (.const empty))))).to₂

theorem primrec_seq : Primrec₂ seq := by
  let X := Shape × Shape
  have li : Primrec (fun p : X => p.1.1.1) := (Primrec.fst.comp Primrec.fst).comp Primrec.fst
  have lo : Primrec (fun p : X => p.1.1.2) := (Primrec.snd.comp Primrec.fst).comp Primrec.fst
  have ri : Primrec (fun p : X => p.2.1.1) := (Primrec.fst.comp Primrec.fst).comp Primrec.snd
  have ro : Primrec (fun p : X => p.2.1.2) := (Primrec.snd.comp Primrec.fst).comp Primrec.snd
  have bound := Primrec.nat_mul.comp li (Primrec.nat_mul.comp
    ((Primrec.snd.comp Primrec.snd).comp (Primrec.fst (α := Shape) (β := Shape)))
    ((Primrec.snd.comp Primrec.snd).comp Primrec.snd))
  have cost := Primrec.nat_add.comp ((Primrec.fst.comp Primrec.snd).comp (Primrec.fst (α := Shape) (β := Shape)))
    ((Primrec.fst.comp Primrec.snd).comp Primrec.snd)
  exact (Primrec.ite (Primrec.eq.comp ro li)
    ((ri.pair lo).pair (cost.pair (Primrec.succ.comp bound))) (.const empty)).to₂

theorem pmax : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : Primrec (fun p : ℕ × ℕ => if p.1 ≤ p.2 then p.2 else p.1) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
  apply (Primrec.to₂ (f := fun p : ℕ × ℕ => max p.1 p.2))
  apply h.of_eq
  intro p
  by_cases hle : p.1 ≤ p.2 <;> simp [hle, Nat.le_of_not_ge]

theorem primrec_parallel : Primrec₂ parallel := by
  let X := Shape × Shape
  have addProj (f : Shape → ℕ) (hf : Primrec f) : Primrec
      (fun p : X => f p.1 + f p.2) := Primrec.nat_add.comp (hf.comp Primrec.fst) (hf.comp Primrec.snd)
  have dim := (addProj _ (Primrec.fst.comp Primrec.fst)).pair (addProj _ (Primrec.snd.comp Primrec.fst))
  have co := addProj _ (Primrec.fst.comp Primrec.snd)
  have bound := pmax.comp (.const 1) (pmax.comp
    ((Primrec.snd.comp Primrec.snd).comp (Primrec.fst (α := Shape) (β := Shape)))
    ((Primrec.snd.comp Primrec.snd).comp Primrec.snd))
  exact (dim.pair (co.pair bound)).to₂

theorem primrec_algebra : Primrec₂ fun A (ops : List Op) => (algebra A).parse ops := by
  exact (primrec_parse (fun p : ℕ × List Op => algebra p.1) empty (fun _ => rfl)
    ((primrec_leaf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
    ((primrec_seq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
    ((primrec_parallel.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
    Prod.snd Primrec.snd).to₂

end Shape
end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- The two charges at a recursive node. `permit` is the interpretation of the
open return environment at the current width; `t` and `s` bound one child. -/
structure Meter (U : Type*) where
  scan : U → ℕ
  arena : U → ℕ
  arena_le : ∀ u, arena u ≤ scan u
  permit : Env → U → ℕ → ℕ → Prop

variable {U X Y : Type*} {m : Meter U} {n n' : ℕ} {u : X → U} {q r v : X → Tree}

/-- Time and resident-space bounds for a specified closed command. -/
noncomputable def ClosedRuns (c : Cmd) (time space : X → ℕ) (q r : X → Tree) : Prop :=
  ∃ C : ℕ, ∀ x env p b, DeckCap b p →
    BoundedFits env c (pile 0 (q x) p) (pile 0 (r x) p)
      (C*(time x+1)) (b+C*(space x+1)) (C*(space x+1))

/-- One fixed instruction segment with an explicit count of recursive invocations. -/
noncomputable def Runs (cmd : Cmd) (m : Meter U) (n : ℕ) (u : X → U) (q r : X → Tree) : Prop :=
  ∃ C : ℕ, ∀ x env t s, m.permit env (u x) t s → ∀ parked base,
    DeckCap base parked → BoundedFits env cmd (pile 0 (q x) parked) (pile 0 (r x) parked)
      (C * (m.scan (u x) + 1) + n * t) (base + (C * (m.arena (u x) + 1) + s))
      (C * (m.arena (u x) + 1) + s)

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- The mathematical row may depend on widths stored in the common header. -/
structure Layout (U H R : Type) where
  Row : U → Type
  header : U → H
  store : ∀ u, Row u → R

variable {U H R : Type} {A i j o : ℕ}

noncomputable abbrev Rows (l : Layout U H R) (u : U) (n : ℕ) := Fin n → l.Row u

noncomputable def packet (l : Layout U H R) {n : ℕ} (u : U) (x : Rows l u n) : H × List R :=
  (l.header u, List.ofFn fun i => l.store u (x i))

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandWidths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two reserve widths from the runtime position table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff
open IntegerMultiplication.Carry IntegerMultiplication.Strip
open NearSquareRoot.GeneratorSyntax

noncomputable section

theorem chargeHeader {I : Type} {k V t : I → ℕ} (area : ∀ i, 2^(k i) ≤ V i)
    (h : Dom k t) : ∃ A : ℕ, ∀ i, t i ≤ A*V i := by
  obtain ⟨d,C,hr⟩ := h
  obtain ⟨B, hB⟩ := polynomial_le_multiple_array_length d
  exact ⟨C*B,fun i => by
    rw [Nat.mul_assoc]
    exact (hr i).trans (Nat.mul_le_mul_left C ((hB (k i)).trans (Nat.mul_le_mul_left B (area i))))⟩

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionGuardRuler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged unary parameters for the guarded position permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication.Carry IntegerMultiplication.Staff IntegerMultiplication.Strip

variable {I : Type} {r : Regime I} {k : I → ℕ}

theorem third_realizes (hk : Realizes r k) :
    Realizes r (fun x => k x / 3) :=
  hk.dividing (Realizes.fix 3)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryInterface
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named command contract for the binary rectangle

The public header contains the common moving width followed by the three
spectator dimension lists. The same command acts on all record streams.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary

open IntegerMultiplication Code Strip Strip.Dims Adic

noncomputable def charge (N w h D : ℕ) := N*(w+(h+1)^D)

noncomputable def time (ρ : ℝ) (M n : ℕ) : ℕ := ⌈(M : ℝ)*((n+1 : ℕ) : ℝ)^ρ⌉₊

end InterchangeROMBinary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedSwap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named physical rectangle for a native full-width chunk swap -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication Code Strip Strip.Dims Adic Packed Staff
open InterchangeROMBinary

variable {X : Type} {r : Regime X} (q : X → Fin 3 × Fin 3) (k : X → ℕ)

noncomputable abbrev front (x : X) := k x % 3 + (swapOf (q x)).front (k x / 3)
noncomputable abbrev gap (x : X) := (swapOf (q x)).gap (k x / 3)
noncomputable abbrev back (x : X) := (swapOf (q x)).back (k x / 3)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionTailFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating the tail transpositions of an involution -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.TailTable

/-- A list of representatives of distinct two-point orbits acts by the
involution precisely on the union of the represented orbits. -/
theorem tailSwaps_fold {α : Type*} [DecidableEq α] (p : Equiv.Perm α)
    (hp : Function.Involutive p) (l : List α) (hn : l.Nodup)
    (h : ∀ i ∈ l, p i ∉ l) (x : α) :
    l.foldl (fun y i => Equiv.swap i (p i) y) x =
      if x ∈ l ∨ p x ∈ l then p x else x := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have hpa : p a ∉ l := fun hm => h a List.mem_cons_self (List.mem_cons_of_mem _ hm)
    have rest : ∀ i ∈ l, p i ∉ l := fun i hm hi =>
      h i (List.mem_cons_of_mem _ hm) (List.mem_cons_of_mem _ hi)
    rw [List.foldl_cons, ih hl rest]
    by_cases hx : x = a
    · subst x
      simp [hp a,ha,hpa]
    by_cases hpx : x = p a
    · subst x
      simp [hp a,ha,hpa]
    have hxa : p x ≠ a := fun eq => hpx ((hp x).symm.trans (congrArg p eq))
    simp [Equiv.swap_apply_of_ne_of_ne hx hpx,hx,hxa]

end Controlled.TailTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionTailTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the bulk restriction and its remaining individual exchanges

A boundary splits the position indices into a bulk prefix and a short suffix.
The program enumerates only the suffix when issuing individual exchanges. An edge
within the suffix is emitted by its smaller endpoint, and an edge crossing the
boundary is emitted by its suffix endpoint.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.TailTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable def tailIndex {n k : ℕ} (i : Fin (k-n)) : Fin k := ⟨n+i.val,by omega⟩

variable {n k : ℕ} (p : Equiv.Perm (Fin k)) (h : n ≤ k)

noncomputable def bulkVal (x : Fin n) : Fin n :=
  let y := p (Fin.castLE h x)
  if hy : y.val < n then ⟨y.val,hy⟩ else x

theorem bulkVal_involutive (hp : Function.Involutive p) : Function.Involutive (bulkVal p h) := by
  intro x
  by_cases hy : (p (Fin.castLE h x)).val < n
  · have e : Fin.castLE h (bulkVal p h x) = p (Fin.castLE h x) := by
      apply Fin.ext; simp [bulkVal,hy]
    have second : p (Fin.castLE h (bulkVal p h x)) = Fin.castLE h x := e ▸ hp (Fin.castLE h x)
    have good : (p (Fin.castLE h (bulkVal p h x))).val < n := second.symm ▸ x.isLt
    have val_of (y : Fin n) (inb : (p (Fin.castLE h y)).val < n) :
        (bulkVal p h y).val = (p (Fin.castLE h y)).val := by simp [bulkVal,inb]
    exact Fin.ext ((val_of _ good).trans (congrArg Fin.val second))
  · have e : bulkVal p h x = x := by simp [bulkVal,hy]
    rw [e,e]

noncomputable def residual (hp : Function.Involutive p) : Equiv.Perm (Fin n) :=
  ⟨bulkVal p h,bulkVal p h,bulkVal_involutive p h hp,bulkVal_involutive p h hp⟩


noncomputable def owners : List (Fin k) :=
  (List.ofFn (tailIndex (k := k) (n := n))).filter (fun j => decide ((p j).val < n ∨ j < p j))

theorem owners_length : (owners (n := n) p).length ≤ k - n :=
  (List.length_filter_le ..).trans (List.length_ofFn.le)

theorem packRows {A B : Type} (l : List A) (keep : A → Prop) [DecidablePred keep]
    (f : A → B) :
    (l.map (fun a => if keep a then [f a] else [])).flatten = (l.filter (fun a => decide (keep a))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : keep a <;> simp [h,ih]


theorem mem_owners (x : Fin k) : x ∈ owners (n := n) p ↔ n ≤ x.val ∧ ((p x).val < n ∨ x < p x) := by
  simp only [owners,List.mem_filter,List.mem_ofFn,decide_eq_true_eq,and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨z,rfl⟩
    exact Nat.le_add_right ..
  · intro hx
    refine ⟨⟨x.val-n,by omega⟩,Fin.ext ?_⟩
    dsimp [tailIndex]
    omega

theorem owners_nodup : (owners (n := n) p).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_ofFn_ofInjective
  intro a b e
  apply Fin.ext
  have t := congrArg Fin.val e
  dsimp [tailIndex] at t
  omega

/-- The extension of the emitted bulk table to all indices fixes the tail. -/
noncomputable def extended (x : Fin k) : Fin k :=
  if x.val < n ∧ (p x).val < n then p x else x

theorem extended_bulk (i : Fin n) (hp : Function.Involutive p) :
    extended (n := n) p (Fin.castLE h i) = Fin.castLE h (residual p h hp i) := by
  apply Fin.ext
  change (extended (n := n) p (Fin.castLE h i)).val = (bulkVal p h i).val
  by_cases hy : (p (Fin.castLE h i)).val < n <;> simp [extended,bulkVal,i.isLt,hy]

theorem extended_tail (x : Fin k) (hx : n ≤ x.val) : extended (n := n) p x = x := by
  simp [extended,not_lt_of_ge hx]

/-- Executing the particular list of tail transpositions returned by the table
generator after the bulk permutation gives the input involution at every position. -/
theorem run_owners (hp : Function.Involutive p) (x : Fin k) :
    (owners (n := n) p).foldl (fun a j => Equiv.swap j (p j) a) (extended (n := n) p x) = p x := by
  have distinct : ∀ i ∈ owners (n := n) p, p i ∉ owners (n := n) p := by
    intro i hi hpi
    rw [mem_owners] at hi hpi
    rw [hp i] at hpi
    omega
  rw [tailSwaps_fold p hp _ (owners_nodup p) distinct]
  by_cases hb : x.val < n ∧ (p x).val < n
  · simp [extended,hb,mem_owners,hp x,Nat.not_le_of_gt hb.1,Nat.not_le_of_gt hb.2]
  · rw [extended,ite_eq_right hb]
    by_cases same : p x = x
    · simp [same]
    · apply ite_eq_left
      simp only [mem_owners,hp x]
      have ne : (p x).val ≠ x.val := fun e => same (Fin.ext e)
      change n ≤ x.val ∧ ((p x).val < n ∨ x.val < (p x).val) ∨ n ≤ (p x).val ∧ (x.val < n ∨ (p x).val < x.val)
      omega

theorem three_chunks_count (p : Equiv.Perm (Fin k)) : (owners (n := 3*(k/3)) p).length ≤ 2 :=
  (owners_length p).trans (by omega)

end Controlled.TailTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running three-chunk programs at the native word width

Deleting the residual positions keeps every chunk port at the same index.
Consequently any list of directed gates acts identically on the bulk at both
widths and preserves the native tail. This permits all gate and swap operations
of a reflected round to execute on the same full-width word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

/-- Apply a word operation to the three complete chunks, carrying the remaining
positions through the operation. -/
noncomputable def extendBulk {k : ℕ} (bulk : (Fin (3 * (k / 3)) → Bool) → Fin (3 * (k / 3)) → Bool)
    (w : Fin k → Bool) (x : Fin k) : Bool :=
  if hx : x.val < 3 * (k / 3) then
    bulk (fun j => w (Fin.castLE (by omega) j)) ⟨x.val,hx⟩
  else w x

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramStream
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial tape assembly of the position-permutation stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code Reflections
set_option synthInstance.maxSize 5000

theorem length_flatMap_le {A B : Type} (l : List A) (f : A → List B) (b : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u := h a List.mem_cons_self
    have v := ih (fun j hj => h j (List.mem_cons_of_mem a hj))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution and preparation cost of the emitted position-permutation stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code Reflections
set_option synthInstance.maxSize 5000

theorem foldl_agree {A B : Type*} {f e : A → B → A} (l : List B) (w : A)
    (h : ∀ a ∈ l, ∀ v, f v a = e v a) : l.foldl f w = l.foldl e w := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons,h a List.mem_cons_self]
    exact ih _ (fun j hj => h j (List.mem_cons_of_mem a hj))

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The uniform table regime for a flat position-permutation sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic Reflections

/-- This family ranges over all record widths before the opcode program or its
polynomial degree is selected. -/
structure TableShape where
  k : ℕ
  p : Equiv.Perm (Fin k)
  width : ℕ

noncomputable def tableMass (ρ : ℝ) (s : TableShape) (d : ℕ) : ℝ :=
  ((2^s.k : ℕ):ℝ)*((s.width : ℝ)+((s.k+1 : ℕ):ℝ)^d)*((s.k+1 : ℕ):ℝ)^ρ

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTableRate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clock of the assembled position-table sweep

When the payload width covers both fixed polynomial degrees, it pays for the
initial descriptor preparation and the table work at every row. The assembled
stream contains at most a constant times the logarithm of the address width
many opcodes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

/-- Cost of one full array pass at exponent `ρ`. -/
noncomputable def rowRate (ρ : ℝ) (k l : ℕ) : ℝ :=
  ((2^k : ℕ) : ℝ) * l * ((k+1 : ℕ) : ℝ)^ρ

/-- Full-array pass cost times the number of guarded passes in a position sweep. -/
noncomputable def tableRate (ρ : ℝ) (k l : ℕ) : ℝ :=
  rowRate ρ k l * ((1 + Nat.clog 2 (k+1) : ℕ) : ℝ)

theorem rowRate_nonneg (ρ : ℝ) (k l : ℕ) : 0 ≤ rowRate ρ k l := by
  unfold rowRate
  positivity

theorem volume_le_rowRate {ρ : ℝ} (hρ : 0 ≤ ρ) (k l : ℕ) :
    ((2^k : ℕ) : ℝ) * l ≤ rowRate ρ k l := by
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 k) hρ

theorem width_le_rowRate {ρ : ℝ} (hρ : 0 ≤ ρ) (k l : ℕ) : (l : ℝ) ≤ rowRate ρ k l := by
  calc
    (l : ℝ) ≤ ((2^k : ℕ) : ℝ) * l := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (Nat.one_le_pow k 2 (by decide)))
    _ ≤ _ := volume_le_rowRate hρ k l

theorem rowRate_le_tableRate (ρ : ℝ) (k l : ℕ) : rowRate ρ k l ≤ tableRate ρ k l := by
  apply le_mul_of_one_le_right (rowRate_nonneg ..)
  exact_mod_cast Nat.le_add_right 1 _

theorem one_le_rowRate {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {l : ℕ} (hl : 0 < l) :
    1 ≤ rowRate ρ k l :=
  (show (1 : ℝ) ≤ l by exact_mod_cast hl).trans (width_le_rowRate hρ k l)

theorem one_le_tableRate {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {l : ℕ} (hl : 0 < l) :
    1 ≤ tableRate ρ k l := (one_le_rowRate hρ k hl).trans (rowRate_le_tableRate ..)

/-- The fitted degree consumes at most one additional payload-width of storage
work per row. -/
theorem tableMass_le_rowRate (ρ : ℝ) (s : TableShape) (d : ℕ) (hd : (s.k+1)^d ≤ s.width) :
    tableMass ρ s d ≤ 2 * rowRate ρ s.k s.width := by
  have cap : ((s.k+1 : ℕ) : ℝ)^d ≤ s.width := by exact_mod_cast hd
  unfold tableMass rowRate
  calc
    _ ≤ ((2^s.k : ℕ) : ℝ) * (s.width + (s.width : ℝ)) * ((s.k+1 : ℕ) : ℝ)^ρ := by
      gcongr
    _ = _ := by ring

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTableRawRate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the physical sweep against a larger width

The emitted stream depends on the position table and address width alone.
Increasing the width in the clock bound can therefore pay for both polynomial
overheads while the machine operates on the original array of records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

theorem tableMass_le_ghostWidth (ρ : ℝ) (s : TableShape) (d D : ℕ) :
    tableMass ρ s d ≤ tableMass ρ { s with width := s.width + (s.k+1)^D } d := by
  unfold tableMass
  dsimp only
  have width : (s.width : ℝ) ≤ (s.width + (s.k+1)^D : ℕ) := by
    exact_mod_cast Nat.le_add_right _ _
  gcongr

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableTags
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Validity flags during padded CRT routing

Rotating the valid interval of an axis preserves the distinction between
residues and padding, for all settings of the other axes. This invariant
persists through inverse routing, so the test for a valid left child can
read the current control coordinate on each axis.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type}

/-- All axes retain their tag on every address. -/
noncomputable def PreservesTags {l : Finset (Fin d)} (p : BlockPerm a E l) : Prop :=
  ∀ x i, (p.perm x i).isLeft = (x i).isLeft

theorem PreservesTags.inverse {l : Finset (Fin d)} {p : BlockPerm a E l} (h : PreservesTags p)
    (x : Address a E) (i : Fin d) : (p.perm.symm x i).isLeft = (x i).isLeft := by
  simpa using (h (p.perm.symm x) i).symm

theorem translate_tag {m : ℕ} {V : Type} (v : ZMod m) (x : ZMod m ⊕ V) :
    (translate v x).isLeft = x.isLeft := by cases x <;> rfl

theorem PreservesTags.parallel {l r : Finset (Fin d)} {p : BlockPerm a E l}
    {q : BlockPerm a E r} (hp : PreservesTags p) (hq : PreservesTags q) (hd : Disjoint l r) :
    PreservesTags (p.parallel q hd) :=
  fun x i => (hq (p.perm x) i).trans (hp x i)

theorem preservesTags_shear {l r : Finset (Fin d)} (hd : Disjoint l r)
    (delta : Address a E → ∀ i, ZMod (a i)) (reads : ∀ x y, Agrees l x y → delta x = delta y) :
    PreservesTags (shear hd delta reads) := by
  intro x i
  change (if i ∈ r then translate (delta x i) (x i) else (x i)).isLeft = _
  split
  · exact translate_tag _ _
  · rfl

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One internal node of the balanced CRT permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

/-- A node whose two child permutations have at most `remaining` levels. -/
structure Stage (d : ℕ) where
  node : List (Fin d)
  remaining : ℕ
  sorted : node.Pairwise (· < ·)
  capacity : node.length ≤ 2 ^ (remaining + 1)

namespace Stage

/-- The node indexed by `j` at an internal level of the full padded permutation. -/
noncomputable def atLevel (d n : ℕ) (hn : n < Nat.clog 2 d)
    (j : Fin (CRTTree.level n (List.finRange d)).length) : Stage d where
  node := (CRTTree.level n (List.finRange d))[j.val]
  remaining := Nat.clog 2 d - n - 1
  sorted := (List.sortedLT_finRange d).pairwise.sublist
    (CRTTree.infix_of_mem_level (List.getElem_mem _)).sublist
  capacity := by
    apply CRTTree.length_le_of_mem_level _ (List.getElem_mem _)
    rw [List.length_finRange, ← pow_add, show (Nat.clog 2 d - n - 1 + 1) + n = Nat.clog 2 d by omega]
    exact Nat.le_pow_clog (by decide) d

variable {d : ℕ} (s : Stage d)

theorem order_halves :
    (CRTTree.left s.node ++ CRTTree.right s.node).Pairwise (· < ·) := by
  simpa only [CRTTree.append_halves] using s.sorted

theorem disjoint :
    Disjoint (CRTTree.left s.node).toFinset (CRTTree.right s.node).toFinset := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (lt_irrefl i) ((List.pairwise_append.mp s.order_halves).2.2 i
    (List.mem_toFinset.mp hi) i (List.mem_toFinset.mp hj))

theorem childCapacity {node : List (Fin d)} (h : node ∈ CRTTree.children s.node) :
    node.length ≤ 2 ^ s.remaining :=
  CRTTree.length_le_of_mem_children (by simpa only [pow_succ, mul_comm] using s.capacity) h

end Stage
end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLayerProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bottom-up execution of all balanced CRT shears

The layers at a parent pair the children's rows from the leaves upwards, and
finish with the parent's own shear. Pairing equally deep rows is correct
because every operation of either subtree reads and writes only its own axes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Stage

variable {d : ℕ}

theorem sortedLeft (s : Stage d) : (CRTTree.left s.node).Pairwise (· < ·) :=
  s.sorted.sublist (List.take_sublist _ _)

theorem sortedRight (s : Stage d) : (CRTTree.right s.node).Pairwise (· < ·) :=
  s.sorted.sublist (List.drop_sublist _ _)

theorem capacityLeft (s : Stage d) : (CRTTree.left s.node).length ≤ 2 ^ s.remaining :=
  CRTTree.length_le_of_mem_children (by simpa only [pow_succ, mul_comm] using s.capacity)
    (by simp [CRTTree.children])

theorem capacityRight (s : Stage d) : (CRTTree.right s.node).length ≤ 2 ^ s.remaining :=
  CRTTree.length_le_of_mem_children (by simpa only [pow_succ, mul_comm] using s.capacity)
    (by simp [CRTTree.children])

/-- Depth-first node order within each row, deepest gates first across rows. -/
noncomputable def layers : (depth : ℕ) → (xs : List (Fin d)) → xs.Pairwise (· < ·) →
    xs.length ≤ 2 ^ depth → List (List (Stage d))
  | 0, _, _, _ => []
  | depth + 1, xs, hs, hc =>
    let s : Stage d := ⟨xs,depth,hs,hc⟩
    List.zipWith (· ++ ·)
      (layers depth (CRTTree.left xs) s.sortedLeft s.capacityLeft)
      (layers depth (CRTTree.right xs) s.sortedRight s.capacityRight) ++ [[s]]

@[simp] theorem length_layers (depth : ℕ) (xs : List (Fin d)) (hs hc) :
    (layers depth xs hs hc).length = depth := by
  induction depth generalizing xs with
  | zero => rfl
  | succ n ih => simp [layers, ih]

variable (a : Fin d → ℕ) (E : Fin d → Type) [∀ i, NeZero (a i)]

structure ActsOn (s : Finset (Fin d)) (f : Equiv.Perm (CRT.Address a E)) : Prop where
  outside : ∀ x i, i ∉ s → f x i = x i
  reads : ∀ x y, CRT.Agrees s x y → CRT.Agrees s (f x) (f y)

variable {a E}

omit [∀ i, NeZero (a i)] in
theorem ActsOn.refl (s : Finset (Fin d)) : ActsOn a E s (Equiv.refl _) :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h⟩

omit [∀ i, NeZero (a i)] in
theorem ActsOn.trans {s : Finset (Fin d)} {f g : Equiv.Perm (CRT.Address a E)}
    (hf : ActsOn a E s f) (hg : ActsOn a E s g) : ActsOn a E s (f.trans g) :=
  ⟨fun x i hi => (hg.outside (f x) i hi).trans (hf.outside x i hi),
    fun x y h => hg.reads _ _ (hf.reads x y h)⟩

omit [∀ i, NeZero (a i)] in
theorem ActsOn.mono {s t : Finset (Fin d)} {f : Equiv.Perm (CRT.Address a E)}
    (hf : ActsOn a E s f) (h : s ⊆ t) : ActsOn a E t f := by
  refine ⟨fun x i hi => hf.outside x i (fun hs => hi (h hs)), ?_⟩
  intro x y he i hi
  by_cases his : i ∈ s
  · exact hf.reads x y (fun j hj => he j (h hj)) i his
  · rw [hf.outside _ _ his, hf.outside _ _ his, he i hi]

omit [∀ i, NeZero (a i)] in
theorem ActsOn.commute {s t : Finset (Fin d)} {f g : Equiv.Perm (CRT.Address a E)}
    (hf : ActsOn a E s f) (hg : ActsOn a E t g) (hd : Disjoint s t) : f.trans g = g.trans f := by
  ext x i
  change g (f x) i = f (g x) i
  by_cases his : i ∈ s
  · rw [hg.outside _ _ (Finset.disjoint_left.mp hd his)]
    apply hf.reads _ _ _ i his
    exact fun j hj => (hg.outside _ _ (Finset.disjoint_left.mp hd hj)).symm
  by_cases hit : i ∈ t
  · rw [hf.outside _ _ his]
    apply hg.reads _ _ _ i hit
    exact fun j hj => hf.outside _ _ (Finset.disjoint_right.mp hd hj)
  rw [hg.outside _ _ hit, hf.outside _ _ his, hf.outside _ _ his, hg.outside _ _ hit]

end CRTTable.Stage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLayerIndex
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Balanced CRT stages in the order used by the serial table generator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Stage

noncomputable def labels {d : ℕ} (s : Stage d) := (s.node, s.remaining)

theorem labels_injective {d : ℕ} : Function.Injective (labels (d := d)) := by
  intro x y h
  cases x
  cases y
  simpa [labels] using h

noncomputable def indexedRows {α : Type*} (height : ℕ) (xs : List α) :=
  (List.range height).map fun r => (CRTTree.level (height-1-r) xs).map (fun node => (node,r))

theorem zipSame {α β γ δ : Type*} (combine : β → γ → δ) (f : α → β) (g : α → γ)
    (xs : List α) : List.zipWith combine (xs.map f) (xs.map g) =
      xs.map (fun t => combine (f t) (g t)) := by
  induction xs <;> simp [*]

theorem projectZip {α β : Type*} (f : α → β) (l r : List (List α)) :
    (List.zipWith (· ++ ·) l r).map (List.map f) =
      List.zipWith (· ++ ·) (l.map (List.map f)) (r.map (List.map f)) := by
  induction l generalizing r with
  | nil => simp
  | cons l ls ih => cases r <;> simp [ih]

theorem indexedRows_succ {α : Type*} (height : ℕ) (xs : List α) :
    indexedRows (height+1) xs =
      List.zipWith (· ++ ·) (indexedRows height (CRTTree.left xs))
        (indexedRows height (CRTTree.right xs)) ++ [[(xs,height)]] := by
  unfold indexedRows
  rw [List.range_succ, List.map_append, zipSame]
  simp only [List.map_cons, List.map_nil, Nat.add_sub_cancel, Nat.sub_self, CRTTree.level]
  congr 1
  apply List.map_congr_left
  intro r hr
  have h := List.mem_range.mp hr
  rw [show height - r = height - 1 - r + 1 by omega, CRTTree.level_succ_eq, List.map_append]

/-- Forgetting proof fields, each bottom-up row contains precisely the nodes
at its distance from the root in the order used to parse the packed header. -/
theorem labels_layers {d : ℕ} (height : ℕ) (xs : List (Fin d)) (hs hc) :
    ((layers height xs hs hc).map (List.map labels)) = indexedRows height xs := by
  induction height generalizing xs with
  | zero => rfl
  | succ height ih =>
    rw [layers, List.map_append, projectZip, ih, ih, indexedRows_succ]
    rfl

/-- Name the exact row of executable stages by its distance from the root. -/
noncomputable def atDepth (d n : ℕ) (hn : n < Nat.clog 2 d) : List (Stage d) :=
  (List.finRange (CRTTree.level n (List.finRange d)).length).map (atLevel d n hn)

theorem labels_atDepth (d n : ℕ) (hn : n < Nat.clog 2 d) :
    (atDepth d n hn).map labels = (CRTTree.level n (List.finRange d)).map
      (fun node => (node,Nat.clog 2 d - 1 - n)) := by
  apply List.ext_getElem
  · simp [atDepth]
  · intro r hr hs
    simp [atDepth, atLevel, labels, Nat.sub_sub, Nat.add_comm]

/-- The indexed table rows are the same rows whose sequential product
realizes the original padded permutation. -/
theorem fullLayers_getElem (d n : ℕ) (hn : n < Nat.clog 2 d) :
    let height := Nat.clog 2 d
    let rows := layers height (List.finRange d) (List.sortedLT_finRange d).pairwise
      (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)
    rows[height-1-n]?.getD [] = atDepth d n hn := by
  let h := Nat.clog 2 d
  let xs := List.finRange d
  let hs := (List.sortedLT_finRange d).pairwise
  have hc : xs.length ≤ 2^h := by simpa [xs,h] using Nat.le_pow_clog (by decide : 1 < 2) d
  let rows := layers h xs hs hc
  let r := h-1-n
  have hr : r < h := by dsimp [r,h]; omega
  have hinner : h-1-r = n := by dsimp [h,r]; omega
  have hr' : r < rows.length := by simpa [rows] using hr
  have eqv := congrArg (fun out => out[r]?) (labels_layers h xs hs hc)
  change ((rows.map (List.map labels))[r]?) = _ at eqv
  simp only [indexedRows, List.getElem?_map, List.getElem?_eq_getElem hr',
    List.getElem?_eq_getElem (show r < (List.range h).length by simpa using hr),
    Option.map_some, List.getElem_range, Option.some.injEq, hinner] at eqv
  dsimp only
  change rows[r]?.getD [] = atDepth d n hn
  rw [List.getElem?_eq_getElem hr']
  apply labels_injective.list_map
  exact eqv.trans (labels_atDepth d n hn).symm

end CRTTable.Stage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableAxes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates supplied by a CRT table at one depth

A local target coordinate is indexed by its node and its position in that
node's right child. These coordinates embed into the original padded box.
Their complement consists exactly of the left-child axes supplying the
complete control setting.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

/-- Nodes at this depth, in table order. -/
noncomputable abbrev LevelNode (d n : ℕ) := Fin (CRTTree.level n (List.finRange d)).length

/-- One target field in a node's table. -/
noncomputable abbrev TargetIndex (d n : ℕ) :=
  (j : LevelNode d n) × Fin (CRTTree.right ((CRTTree.level n (List.finRange d))[j.val])).length

/-- Original padded axis of the specified target field. -/
noncomputable def targetAxis (d n : ℕ) (i : TargetIndex d n) : Fin d :=
  (CRTTree.right ((CRTTree.level n (List.finRange d))[i.1.val]))[i.2.val]

theorem target_mem_node (d n : ℕ) (i : TargetIndex d n) :
    targetAxis d n i ∈ (CRTTree.level n (List.finRange d))[i.1.val] :=
  (List.drop_sublist _ _).subset (List.getElem_mem ..)

theorem targetAxis_injective (d n : ℕ) : Function.Injective (targetAxis d n) := by
  intro ⟨j,i⟩ ⟨k,l⟩ h
  let nodes := CRTTree.level n (List.finRange d)
  have hm (a : TargetIndex d n) : targetAxis d n a ∈ nodes[a.1.val] := target_mem_node d n a
  have hs := CRTTree.pairwise_disjoint_level n (List.nodup_finRange d)
  have hn {r s : LevelNode d n} (hr : r < s) : (nodes[r.val]).Disjoint nodes[s.val] :=
    List.pairwise_iff_getElem.mp hs _ _ r.isLt s.isLt hr
  have hjk : j = k := by
    rcases lt_trichotomy j k with lt|eq|gt
    · exact ((hn lt) (hm ⟨j,i⟩) (h.symm ▸ hm ⟨k,l⟩)).elim
    · exact eq
    · exact ((hn gt) (hm ⟨k,l⟩) (h ▸ hm ⟨j,i⟩)).elim
  subst k
  have hnodes : nodes.flatten.Nodup := by simpa only [nodes,CRTTree.flatten_level] using List.nodup_finRange d
  have hx := List.nodup_flatten.mp hnodes |>.1 nodes[j.val] (List.getElem_mem ..)
  have hr : (CRTTree.right nodes[j.val]).Nodup := hx.sublist (List.drop_sublist _ _)
  have hil : i = l := hr.injective_get h
  subst l
  rfl

theorem mem_targetAxis_range (d n : ℕ) (g : Fin d) :
    g ∈ Set.range (targetAxis d n) ↔
      g ∈ (CRTTree.level n (List.finRange d)).flatMap CRTTree.right := by
  constructor
  · rintro ⟨⟨j,i⟩,rfl⟩
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (h := j.isLt), List.getElem_mem (h := i.isLt)⟩
  · intro hg
    obtain ⟨node,hnode,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hnode
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨⟨j,i⟩,rfl⟩

/-- Padded coordinates held fixed by every lookup at this depth. -/
noncomputable abbrev ExternalAxis (d n : ℕ) := {g : Fin d // g ∉ Set.range (targetAxis d n)}

theorem mem_controls_iff_external (d n : ℕ) (g : Fin d) :
    g ∈ CRTTree.controls n (List.finRange d) ↔ g ∉ Set.range (targetAxis d n) := by
  rw [mem_targetAxis_range]
  constructor
  · intro hc ht
    exact (CRTTree.controls_disjoint_targets n (List.nodup_finRange d)).1 hc ht
  · intro he
    have hf : g ∈ (CRTTree.level n (List.finRange d)).flatten := by simp
    obtain ⟨node,hn,hg⟩ := List.mem_flatten.mp hf
    have hparts : g ∈ CRTTree.left node ++ CRTTree.right node := by simpa using hg
    rcases List.mem_append.mp hparts with hl|hr
    · exact List.mem_flatMap.mpr ⟨node, hn, hl⟩
    · exact (he (List.mem_flatMap.mpr ⟨node, hn, hr⟩)).elim

theorem external_iff_mem_left (d n : ℕ) (g : Fin d) :
    g ∉ Set.range (targetAxis d n) ↔
      ∃ j : LevelNode d n, g ∈ CRTTree.left ((CRTTree.level n (List.finRange d))[j.val]) := by
  rw [← mem_controls_iff_external, CRTTree.controls, List.mem_flatMap]
  constructor
  · rintro ⟨node,hn,hg⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hn
    exact ⟨j,hg⟩
  · rintro ⟨j,hg⟩
    exact ⟨_,List.getElem_mem ..,hg⟩

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableAxisList
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contiguous lists of CRT axes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

/-- Serializing the moduli of a contiguous node agrees with slicing the
globally serialized moduli at the node's first position. -/
theorem axisSlice {d : ℕ} (a : Fin d → ℕ) (js : List (Fin d)) (base : ℕ)
    (hpos : ∀ k (hk : k < js.length), js[k].val = base + k) :
    js.map (fun j => tally (a j)) =
      ((List.ofFn (fun j => tally (a j))).drop base).take js.length := by
  have hlen : js.length ≤ d - base := by
    by_cases he : js.length = 0
    · omega
    have hk : js.length - 1 < js.length := by omega
    have hb := js[js.length - 1].isLt
    rw [hpos _ hk] at hb
    omega
  apply List.ext_getElem
  · simp [Nat.min_eq_left hlen]
  · intro k hk h'
    rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    exact congrArg (fun j => tally (a j)) (Fin.ext (hpos k (by simpa using hk)))

/-- The rows before a pivot are exactly the axes with smaller global index. -/
theorem axisPrefix {d : ℕ} (js : List (Fin d)) (base : ℕ)
    (hpos : ∀ k (hk : k < js.length), js[k].val = base + k) (i : Fin js.length) :
    (js.take i.val).toFinset = js.toFinset.filter (· < js[i.val]) := by
  ext j
  simp only [List.mem_toFinset, Finset.mem_filter]
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_take]
    have hki : k < i.val := by simpa [Nat.min_eq_left i.isLt.le] using hk
    refine ⟨List.getElem_mem _, ?_⟩
    apply Fin.lt_def.mpr
    rw [hpos, hpos]
    omega
  · rintro ⟨hj, hi⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
    have hki : k < i.val := by
      change js[k].val < js[i.val].val at hi
      rwa [hpos, hpos, Nat.add_lt_add_iff_left] at hi
    have ht : k < (js.take i.val).length := by simp [hki]
    simpa only [List.getElem_take] using (List.getElem_mem ht)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded setup for the triangular CRT coefficient table

The stack program builds row `i` in ascending column order. A column
uses a modular fold on the radices between its index and `i`. Every
intermediate residue fits in the unary modulus delimiter, including on
malformed input. Prefix place values appear only in the correctness proof.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

/-- A product of earlier radices is a unit modulo the current radix. -/
theorem window_coprime (l : List ℕ) (hl : l.Pairwise Nat.Coprime)
    {i j : ℕ} (hi : i < l.length) :
    (((l.take i).drop j).prod).Coprime l[i] := by
  apply Nat.coprime_list_prod_left_iff.mpr
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hx)
  rw [List.getElem_take]
  simp only [List.length_take, min_eq_left hi.le] at hk
  exact List.pairwise_iff_getElem.mp hl k i (hk.trans hi) hi hk

/-- Inverting the intervening radices gives the ratio of the two place values,
even when the place values themselves are much larger than the modulus. -/
theorem window_inverse_prefix (l : List ℕ) {j i u m : ℕ} (hji : j ≤ i)
    (hu : u * ((l.take i).drop j).prod ≡ 1 [MOD m]) :
    u * (l.take i).prod ≡ (l.take j).prod [MOD m] := by
  have h := congrArg List.prod (List.take_append_drop j (l.take i))
  simp only [List.prod_append, List.take_take, min_eq_left hji] at h
  rw [← h]
  simpa only [mul_left_comm, mul_one] using hu.mul_left (l.take j).prod

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical table generation for a controlled CRT tree join

One invocation consumes a direction bit, two lists of axis descriptors, and
the supplied control bits in MSF field order. It writes one full lookup table
per target axis. Both checking the control and solving its triangular system
are charged to the fixed polynomial-time stack program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

noncomputable abbrev NodeQuery := Bool × List Descriptor × List Descriptor × List Bool

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableControlPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing a complete CRT control setting at one depth

Axis lists run from the least to most significant axis. A control header
concatenates the selected axis fields in the opposite order, keeping the
bits of each individual MSF field in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

variable {α : Type*}

/-- The raw MSF field string on a list of axes in increasing significance. -/
noncomputable def packFields (bits : α → List Bool) (xs : List α) : List Bool :=
  xs.reverse.flatMap bits

/-- The single raw control word provided to the full level's table solver. -/
noncomputable def packedControl (n : ℕ) (axes : List α) (bits : α → List Bool) : List Bool :=
  packFields bits (CRTTree.controls n axes)

theorem packFields_length (bits : α → List Bool) (xs : List α) :
    (packFields bits xs).length = (xs.map (fun i => (bits i).length)).sum := by
  simp [packFields, List.length_flatMap, List.map_reverse]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInterval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CRT coefficients within a consecutive block

A node of the balanced routing tree can generate its coefficients from its own
moduli. The modular fold for a column uses exactly the same interval of radices
as the fold for its global column, hence the two bounded inverses coincide.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

theorem window_slice {α : Type*} (l : List α) {k b i j : ℕ} (hi : i ≤ b) :
    ((((l.drop k).take b).take i).drop j) = (l.take (k + i)).drop (k + j) := by
  rw [List.take_take, min_eq_left hi, List.take_drop, List.drop_drop]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableMerge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identifying generated tables with a CRT merge

On an occupied control address the data passed to the table generator are
the MSF coordinate fields after the two child permutations. This theorem
identifies the entries of its actual output lists with the corresponding
rotation in the full padded CRT machine model.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

noncomputable def magnitude {m : ℕ} {E : Type} (v : ZMod m ⊕ E) : ℕ :=
  v.elim ZMod.val (fun _ => 0)

theorem magnitude_lt {m : ℕ} [NeZero m] {E : Type} (v : ZMod m ⊕ E) :
    magnitude v < m := by
  cases v with
  | inl z => exact ZMod.val_lt _
  | inr _ => exact Nat.pos_of_ne_zero (NeZero.ne _)

variable {d : ℕ} (a : Fin d → ℕ) {E : Fin d → Type}

/-- Interpret a padded coordinate in the binary address. Values beyond the
modulus are encoded immediately after the valid residues. -/
noncomputable def coordinate {m L : ℕ} {V : Type} (pad : V → Fin (L-m)) : ZMod m ⊕ V → ℕ
  | .inl v => v.val
  | .inr v => m + (pad v).val

theorem coordinate_lt {m L : ℕ} [NeZero m] {V : Type} (pad : V → Fin (L-m))
    (h : m ≤ L) (v : ZMod m ⊕ V) : coordinate pad v < L := by
  cases v with
  | inl v => exact (ZMod.val_lt v).trans_le h
  | inr v =>
    change m + (pad v).val < L
    have := (pad v).isLt
    omega

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableEntry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a physical CRT table at the current target coordinate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

theorem coordinate_translated {m L : ℕ} [NeZero m] {V : Type}
    (pad : V → Fin (L-m)) (v : ZMod m ⊕ V) (δ : ZMod m) (inv : Bool) :
    coordinate pad ((bif inv then (CRT.translate δ).symm else CRT.translate δ) v) =
      if coordinate pad v < m then
        ((coordinate pad v : ZMod m) + (bif inv then -δ else δ)).val
      else coordinate pad v := by
  cases inv <;> cases v with
  | inl r => simp [CRT.translate, coordinate, ZMod.val_lt]
  | inr e => simp [CRT.translate, coordinate]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLevelEntry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the correct shear value from a packed whole-level CRT table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g - a g))

noncomputable def addressField (y : CRT.Address a E) (g : Fin d) : List Bool :=
  (Bits.phrase (w g) (coordinate (pad g) (y g))).reverse

theorem level_node_consecutive {n : ℕ} {node : List (Fin d)}
    (hm : node ∈ CRTTree.level n (List.finRange d)) :
    ∃ start : ℕ, ∀ u : ℕ, (hu : u < (CRTTree.left node ++ CRTTree.right node).length) →
      ((CRTTree.left node ++ CRTTree.right node)[u]).val = start+u := by
  obtain ⟨start,_,h⟩ := CRTTree.finRange_node_addresses hm
  refine ⟨start, ?_⟩
  simp only [CRTTree.append_halves]
  intro u hu
  have he := congrArg (fun l : List ℕ => l[u]?) h
  simpa [List.getElem?_eq_getElem, hu] using he

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableWordPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural port permutations of a padded CRT axis -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

noncomputable def addInside {m L : ℕ} [NeZero m] (hm : m ≤ L)
    (δ : ZMod m) (j : Fin L) : Fin L :=
  if j.val < m then ⟨((j.val : ZMod m) + δ).val,(ZMod.val_lt _).trans_le hm⟩ else j

theorem addInside_val {m L : ℕ} [NeZero m] (hm : m ≤ L)
    (δ : ZMod m) (j : Fin L) :
    (addInside hm δ j).val = if j.val < m then ((j.val : ZMod m) + δ).val else j.val := by
  by_cases h : j.val < m <;> simp [addInside,h]

theorem addInside_inverse {m L : ℕ} [NeZero m] (hm : m ≤ L)
    (δ : ZMod m) (j : Fin L) : addInside hm (-δ) (addInside hm δ j) = j := by
  apply Fin.ext
  by_cases h : j.val < m
  · simp only [addInside_val, ite_eq_left h, ite_eq_left (ZMod.val_lt _), ZMod.natCast_zmod_val,
      add_neg_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  · simp [addInside_val,h]

/-- A controlled modular translation with all unused binary ports fixed. -/
noncomputable def portPerm {m L : ℕ} [NeZero m] (hm : m ≤ L) (δ : ZMod m) : Equiv.Perm (Fin L) where
  toFun := addInside hm δ
  invFun := addInside hm (-δ)
  left_inv := addInside_inverse hm δ
  right_inv j := by simpa using addInside_inverse hm (-δ) j

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete CRT address as external coordinates and target word fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

/-- Numeric rank of a padded axis is residue first, followed by padding. -/
noncomputable def axisNumber {m L : ℕ} [NeZero m] (h : m ≤ L) : ZMod m ⊕ Fin (L-m) ≃ Fin L :=
  let valid : ZMod m ≃ Fin m := {
    toFun := fun x => ⟨x.val,ZMod.val_lt x⟩
    invFun := fun x => x.val
    left_inv := fun x => ZMod.natCast_zmod_val _
    right_inv := fun x => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]) }
  ((valid.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_sub_of_le h))

theorem axisNumber_val {m L : ℕ} [NeZero m] (h : m ≤ L) (z : ZMod m ⊕ Fin (L-m)) :
    (axisNumber h z).val = coordinate id z := by
  cases z <;> rfl

noncomputable def fieldOrder (d n : ℕ) : ExternalAxis d n ⊕ TargetIndex d n ≃ Fin d :=
  Equiv.ofBijective (Sum.elim Subtype.val (targetAxis d n)) (by
    constructor
    · intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext h)
        | inr y => exact (x.property ⟨y,h.symm⟩).elim
      | inr x =>
        cases y with
        | inl y => exact (y.property ⟨x,h⟩).elim
        | inr y => exact congrArg Sum.inr (targetAxis_injective d n h)
    · intro g
      by_cases h : g ∈ Set.range (targetAxis d n)
      · obtain ⟨b,rfl⟩ := h
        exact ⟨Sum.inr b,rfl⟩
      · exact ⟨Sum.inl ⟨g,h⟩,rfl⟩)

noncomputable abbrev AxisValue {d : ℕ} (a w : Fin d → ℕ) (g : Fin d) :=
  ZMod (a g) ⊕ Fin (2^w g-a g)

noncomputable abbrev ExternalValues {d : ℕ} (a w : Fin d → ℕ) (n : ℕ) :=
  (g : ExternalAxis d n) → AxisValue a w g.val

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padded CRT routing by the levels of physical lookup tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Stage

/-- The executable gate rows, deepest first, with the same node order as the
table generator. Empty children retain their place in the row. -/
noncomputable def bottomUp (d : ℕ) : List (List (Stage d)) :=
  (List.finRange (Nat.clog 2 d)).map fun r =>
    atDepth d (Nat.clog 2 d - 1 - r.val) (by have := r.isLt; omega)

theorem bottomUp_eq_layers (d : ℕ) :
    bottomUp d = layers (Nat.clog 2 d) (List.finRange d) (List.sortedLT_finRange d).pairwise
      (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d) := by
  apply List.ext_getElem
  · simp [bottomUp]
  · intro r hr hr'
    have h : r < Nat.clog 2 d := by simpa [bottomUp] using hr
    let n := Nat.clog 2 d - 1 - r
    have hn : n < Nat.clog 2 d := by dsimp [n]; omega
    have eqv := fullLayers_getElem d n hn
    have hre : Nat.clog 2 d - 1 - n = r := by dsimp [n]; omega
    dsimp only at eqv
    rw [hre, List.getElem?_eq_getElem hr'] at eqv
    simpa [bottomUp,n] using eqv.symm

variable {d : ℕ} (a : Fin d → ℕ) (E : Fin d → Type) [∀ j, NeZero (a j)]

theorem nodes_atDepth (n : ℕ) (hn : n < Nat.clog 2 d) :
    (atDepth d n hn).map node = CRTTree.level n (List.finRange d) := by
  apply List.ext_getElem <;> simp [atDepth,atLevel]

theorem atDepth_disjoint (n : ℕ) (hn : n < Nat.clog 2 d) :
    (atDepth d n hn).Pairwise (fun s t => s.node.Disjoint t.node) := by
  apply (List.pairwise_map (f := node)).mp
  rw [nodes_atDepth]
  apply CRTTree.pairwise_disjoint_level
  exact List.nodup_finRange _

end CRTTable.Stage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedLayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating a whole padded CRT level to controlled permutations of words

Each target's port permutation is determined by the external coordinates.
Zeros in the target fields give one complete padded address representing
any such control setting. Correctness of the physical table on all ports
and correctness on the current address then identify the simultaneous action.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) [∀ i, NeZero (a i)] (hwidth : ∀ g, a g ≤ 2^w g)

noncomputable abbrev AxisPadding (g : Fin d) := Fin (2^w g - a g)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact execution of all compiled CRT switch layers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

noncomputable def depthOrder (d : ℕ) : List (Fin (Nat.clog 2 d)) :=
  (List.finRange (Nat.clog 2 d)).map fun r =>
    ⟨Nat.clog 2 d - 1 - r.val, by have := r.isLt; omega⟩

theorem depthOrder_rows (d : ℕ) :
    (depthOrder d).map (fun n => Stage.atDepth d n.val n.isLt) = Stage.bottomUp d := by
  simp [depthOrder,Stage.bottomUp,List.map_map,Function.comp_def]

/-- Ordered sequence of individual, simultaneous Beneš layers. Inverting
the padded CRT reverses the order of the depths and uses the inverse tables
at each depth. The local switch interpreter is identical in both directions. -/
noncomputable def switchOrder (d D : ℕ) (inv : Bool) : List (Fin (Nat.clog 2 d) × Bool × ℕ) :=
  (bif inv then (depthOrder d).reverse else depthOrder d).flatMap
    fun n => (Benes.executionOrder D).map (fun t => (n,t))

theorem switchOrder_length (d D : ℕ) (inv : Bool) :
    (switchOrder d D inv).length = (Nat.clog 2 d)*(2*D) := by
  cases inv <;> simp [switchOrder,depthOrder,List.length_flatMap,Function.comp_def]

variable {d : ℕ} (a w : Fin d → ℕ) [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)

theorem fold_conjugate {A B T : Type*} (e : A ≃ B) (f : T → Equiv.Perm B)
    (ts : List T) (x : A) :
    e (ts.foldl (fun y t => (e.trans ((f t).trans e.symm)) y) x) =
      ts.foldl (fun y t => f t y) (e x) := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    exact (ih (e.symm (f t (e x)))).trans (congrArg (fun z => ts.foldl (fun y t => f t y) z)
      (e.apply_symm_apply _))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrefix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projecting the CRT controls from the most-significant-first prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {α : Type*}

/-- Count the bits before the first occurrence of an axis in MSF order. -/
noncomputable def fieldOffset [DecidableEq α] (width : α → ℕ) : List α → α → ℕ
  | [], _ => 0
  | i :: is, j => if i = j then 0 else width i + fieldOffset width is j

/-- Position of a bit in the full address. Axes are given in increasing
significance and bit indices within an axis are in MSF order. -/
noncomputable def fieldPosition [DecidableEq α] (width : α → ℕ) (axes : List α) (i : α) (k : Fin (width i)) : ℕ :=
  fieldOffset width axes.reverse i + k.val

theorem offset_lt [DecidableEq α] (width : α → ℕ) (axes : List α) (i : α)
    (hi : i ∈ axes) (k : Fin (width i)) :
    fieldOffset width axes i + k.val < (axes.map width).sum := by
  induction axes with
  | nil => cases hi
  | cons j js ih =>
    by_cases he : j = i
    · subst j
      simp only [fieldOffset, ↓reduceIte, Nat.zero_add, List.map_cons, List.sum_cons]
      omega
    · have h := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he))
      simp only [fieldOffset, he, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem fieldPosition_lt [DecidableEq α] (width : α → ℕ) (axes : List α) (i : α)
    (hi : i ∈ axes) (k : Fin (width i)) : fieldPosition width axes i k < (axes.map width).sum := by
  simpa [fieldPosition, List.map_reverse] using offset_lt width axes.reverse i (by simpa using hi) k

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrefixProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the prefix reader's position fields from the padded widths

The input lists axes in increasing significance. A field's absolute MSF offset
is the sum of the widths of the axes following it. The balanced-tree split is
applied to these annotated fields to select the external reader's positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {α : Type*} [DecidableEq α]

theorem fieldOffset_append (width : α → ℕ) (xs ys : List α) (i : α) :
    fieldOffset width (xs ++ ys) i = if i ∈ xs then fieldOffset width xs i else
      (xs.map width).sum + fieldOffset width ys i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = i
    · subst x
      simp [fieldOffset]
    · by_cases hm : i ∈ xs <;> simp [fieldOffset, h, Ne.symm h, hm, ih, Nat.add_assoc]

theorem fieldOffset_suffix (width : α → ℕ) (xs : List α) (hn : xs.Nodup) (j : ℕ)
    (hj : j < xs.length) :
    fieldOffset width xs.reverse xs[j] = ((xs.drop (j+1)).map width).sum := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    cases j with
    | zero => simp [fieldOffset_append, hx, fieldOffset, List.map_reverse]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      simpa [List.reverse_cons, fieldOffset_append, List.getElem_mem] using ih hxs j hj'

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStageSlots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating the target blocks of a CRT stage on the coded machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- The exact finite indices corresponding to the order on the output tape. -/
noncomputable def targetOrder (d n : ℕ) : List (TargetIndex d n) :=
  (List.finRange (CRTTree.level n (List.finRange d)).length).sigma
    (fun j => List.finRange (CRTTree.right ((CRTTree.level n (List.finRange d))[j.val])).length)

theorem targetOrder_nodup (d n : ℕ) : (targetOrder d n).Nodup :=
  (List.nodup_finRange _).sigma (fun _ => List.nodup_finRange _)

theorem targetOrder_complete (d n : ℕ) (b : TargetIndex d n) : b ∈ targetOrder d n := by
  rcases b with ⟨j,i⟩
  simp [targetOrder]

noncomputable def targetRank (d n : ℕ) : Fin (targetOrder d n).length ≃ TargetIndex d n :=
  Equiv.ofBijective (targetOrder d n).get ⟨(targetOrder_nodup d n).injective_get, fun b =>
    List.mem_iff_get.mp (targetOrder_complete d n b)⟩

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBoxRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correct ordered CRT switch programs for the generated mixed-radix box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- Binary coordinate width of an axis of the generated box. -/
noncomputable def axisWidth (box : List (ℕ × ℕ)) (g : Fin box.length) := (box.get g).1

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPhysicalBits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected Walsh bits in the physical tape address

The synchronized local slots use the high bit in the first axis of each
participating block. The positions here are ordinary least-significant-bit
offsets in the linear stream address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Finset
variable {box : List (ℕ × ℕ)}
  {k l : ℕ}

theorem offset_eq (i : Fin box.length) :
    offset i = ∑ j ∈ Iio i, (box.get j).1 := by
  unfold offset
  symm
  exact sum_bij' (fun (j : Fin box.length) hj => (⟨j.val, show j < i from mem_Iio.mp hj⟩ : Fin i.val))
    (fun j _ => Fin.castLE i.isLt.le j)
    (fun _ _ => mem_univ _) (fun j _ => mem_Iio.mpr j.isLt)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem offset_add_width (i : Fin box.length) :
    offset i + (box.get i).1 = ∑ j ∈ insert i (Iio i), (box.get j).1 := by
  rw [sum_insert (by simp), offset_eq, Nat.add_comm]

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNumericPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a CRT axis word from its global record number

The arithmetic record index places the first axis at the low end. The
prefix reader numbers bits from the high end, including inside each axis.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication

theorem before_field {α : Type*} [DecidableEq α] (w : α → ℕ) (b : α)
    (pre post : List α) (h : b ∉ pre) :
    fieldOffset w (pre ++ b::post) b = (pre.map w).sum := by
  induction pre with
  | nil => simp [fieldOffset]
  | cons x xs ih =>
    have hx : x ≠ b := fun e => h (by simp [e])
    have hs : b ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [fieldOffset, hx, ih hs]

variable {box : List (ℕ × ℕ)}
  {k l : ℕ}

theorem finEquiv_val {n : ℕ} [NeZero n] (x : Fin n) :
    (ZMod.finEquiv n x).val = x.val := by
  cases n <;> first | exact Fin.elim0 x | rfl

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPhysicalFiber
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectator coordinates in the flat selected Walsh transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Finset

variable {box : List (ℕ × ℕ)}
  {k L : ℕ}

/-- Physical addresses agree at every bit outside the chosen Walsh set. -/
noncomputable def offBits (active : Finset (Fin k)) (x y : Fin (2^k)) : Prop :=
  ∀ p : Fin k, p ∉ active → x.val.testBit p.val = y.val.testBit p.val

/-- The number of physical Walsh signs contributed at two record addresses. -/
noncomputable def physicalOverlap (bits : Finset (Fin k)) (x y : Fin (2^k)) : ℕ :=
  (bits.filter fun p => x.val.testBit p.val ∧ y.val.testBit p.val).card

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpRoots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer root addresses of the two chirp coefficient tables

The angle reductions use Euclidean remainders so every root index is valid
even for the negative indices in the zero-extended convolution kernel.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open Finset ComplexConjugate

noncomputable def residue (d : ℕ) (x : ℤ) : ℕ := (x % (d : ℤ)).toNat

/-- Root address of the zero-extended chirp at displacement `h` and frequency `ξ`. -/
noncomputable def bluesteinIndex (a r ξ : ℕ) (h : ℤ) : ℕ :=
  residue (2*a*r) (-h^2 * r + 2*a*ξ*h)

/-- Root address of the periodic chirp in the diagonal spectrum at frequency `ξ`. -/
noncomputable def spectrumIndex (a ξ h : ℕ) : ℕ :=
  residue (2*a) (2*(ξ : ℤ)*h - (h : ℤ)^2 - (a % 2 : ℕ)*h)

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guard bits for the normalized chirp sums

Each Bluestein multiplier and each restoration diagonal entry is one normalized
sum of at most `2 * a` phases. The integer accumulator adds the real and
imaginary numerators exactly before multiplying by one integer approximation
to the inverse square root. The error accounts for both input approximations
and a final rounding to the working grid.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open Finset

/-- Displacement read on the `h`-th pass of the Bluestein kernel loop. -/
noncomputable def displacement (a : ℕ) (h : Fin (2*a-1)) : ℤ := h.val + 1 - a

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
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

/-- Integer numerator of the downward-rounded square root on the grid of mesh `2⁻ᵖ`. -/
noncomputable def sqrtNumerator (S p : ℕ) : ℕ :=
  Nat.sqrt (S * (2 ^ p) ^ 2)

theorem sqrtNumerator_interval (S p : ℕ) :
    (sqrtNumerator S p : ℝ) ≤ Real.sqrt S * (2 : ℝ) ^ p ∧
    Real.sqrt S * (2 : ℝ) ^ p < (sqrtNumerator S p : ℝ) + 1 := by
  have h : Real.sqrt ((S * (2 ^ p) ^ 2 : ℕ) : ℝ) = Real.sqrt S * (2 : ℝ) ^ p := by
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  rw [← h]
  exact ⟨Real.nat_sqrt_le_real_sqrt, Real.real_sqrt_lt_nat_sqrt_succ⟩

/-- For a box with `S ≤ 2^k` occupied cells, the stored numerator uses at most
`p + k + 1` binary digits. -/
theorem sqrtNumerator_lt_pow {S k : ℕ} (p : ℕ) (hS : S ≤ 2 ^ k) :
    sqrtNumerator S p < 2 ^ (p + k + 1) := by
  have h1 : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have h2 : S ≤ (2 ^ k) ^ 2 := hS.trans (by nlinarith)
  have h3 : sqrtNumerator S p ≤ 2 ^ (p + k) := by
    unfold sqrtNumerator
    have h := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right ((2 ^ p) ^ 2) h2)
    have he : (2 ^ k) ^ 2 * (2 ^ p) ^ 2 = (2 ^ (p + k) : ℕ) ^ 2 := by rw [pow_add]; ring
    rwa [he, Nat.sqrt_eq'] at h
  exact h3.trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos (p+k); omega)

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionInvSqrtWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Downward-rounded reciprocal square roots on the integer multiplier's grid

For a positive axis length `a`, divide the integer square-root numerator at
fractional precision `p` by `a`. Both divisions round down, so the result is
exactly the floor of the target scaled by `2^p`. The setup program uses the
same binary words as the P192 square-root and Euclidean-division routines.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

noncomputable def invSqrtNumerator (a p : ℕ) : ℕ := sqrtNumerator a p / a

theorem invSqrtNumerator_interval {a : ℕ} (ha : 0 < a) (p : ℕ) :
    (invSqrtNumerator a p : ℝ) ≤ (Real.sqrt a)⁻¹ * (2 : ℝ) ^ p ∧
    (Real.sqrt a)⁻¹ * (2 : ℝ) ^ p < (invSqrtNumerator a p : ℝ) + 1 := by
  let q := invSqrtNumerator a p
  have h₁ : q * a ≤ sqrtNumerator a p := Nat.div_mul_le_self _ _
  have h₂ : sqrtNumerator a p + 1 ≤ (q + 1) * a := by
    have hrem := Nat.mod_lt (sqrtNumerator a p) ha
    have hsum := Nat.div_add_mod (sqrtNumerator a p) a
    change sqrtNumerator a p + 1 ≤ (sqrtNumerator a p / a + 1) * a
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ a]
    omega
  have hr₁ : (q : ℝ) * a ≤ sqrtNumerator a p := by exact_mod_cast h₁
  have hr₂ : (sqrtNumerator a p : ℝ) + 1 ≤ (q + 1 : ℝ) * a := by exact_mod_cast h₂
  have hr : 0 < (a : ℝ) := by exact_mod_cast ha
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 hr
  have cancel : (Real.sqrt a)⁻¹ * (a : ℝ) = Real.sqrt a := by
    calc
      _ = (Real.sqrt a)⁻¹ * (Real.sqrt a)^2 := congrArg _ (Real.sq_sqrt hr.le).symm
      _ = _ := by rw [pow_two, inv_mul_cancel_left₀ hs.ne']
  have swap : (Real.sqrt a)⁻¹ * (2 : ℝ)^p * a = Real.sqrt a * (2 : ℝ)^p := by
    rw [mul_right_comm, cancel]
  obtain ⟨hl, hu⟩ := sqrtNumerator_interval a p
  constructor
  · apply (mul_le_mul_iff_left₀ hr).mp
    rw [swap]
    exact hr₁.trans hl
  · apply (mul_lt_mul_iff_left₀ hr).mp
    rw [swap]
    exact hu.trans_le hr₂

theorem invSqrtNumerator_le (a p : ℕ) : invSqrtNumerator a p ≤ 2 ^ p := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [invSqrtNumerator]
  have hs : 1 ≤ Real.sqrt a := (Real.one_le_sqrt).mpr (by exact_mod_cast ha)
  have h := (invSqrtNumerator_interval ha p).1
  have h' : (Real.sqrt a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hh : (invSqrtNumerator a p : ℝ) ≤ (2 : ℝ)^p :=
    h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2 : ℝ)^p))
  exact_mod_cast hh

theorem invSqrtNumerator_fits {p w : ℕ} (a : ℕ) (hw : p + 1 ≤ w) :
    invSqrtNumerator a p < 2^w := (invSqrtNumerator_le a p).trans_lt
  (Nat.pow_lt_pow_right (by decide) (by omega))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct natural bit ports for a physical CRT subbatch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code

noncomputable section

noncomputable abbrev Port {d : ℕ} (w : Fin d → ℕ) := (g : Fin d) × Fin (w g)

/-- External fields occur in descending axis order and MSF port order. -/
noncomputable def externalSlots {d : ℕ} (w : Fin d → ℕ) (n : ℕ) : List (Port w) :=
  (CRTTree.controls n (List.finRange d)).reverse.sigma (fun g => List.finRange (w g))

theorem externalSlots_nodup {d : ℕ} (w : Fin d → ℕ) (n : ℕ) : (externalSlots w n).Nodup :=
by
  apply List.Nodup.sigma
  · simpa using (CRTTree.controls_sublist n _).nodup (List.nodup_finRange d)
  · exact fun _ => List.nodup_finRange _

theorem externalSlots_mem {d : ℕ} {w : Fin d → ℕ} {n : ℕ} (p : Port w) :
    p ∈ externalSlots w n ↔ p.1 ∉ Set.range (targetAxis d n) := by
  obtain ⟨g,i⟩ := p
  simp [externalSlots, mem_controls_iff_external]

noncomputable abbrev Chosen {d b n : ℕ} (sel : Fin b → Fin (targetOrder d n).length) (q : Fin b) :=
  targetAxis d n (targetRank d n (sel q))

/-- The remaining word ports of the selected fields, in batch order. -/
noncomputable def localSlots {d b n : ℕ} (w : Fin d → ℕ) (sel : Fin b → Fin (targetOrder d n).length)
    (j : ℕ) : List (Port w) :=
  (List.ofFn (Chosen sel)).sigma fun g => (List.finRange (w g)).eraseIdx j

theorem rest_mem {v : ℕ} (r : Fin v) (j : ℕ) :
    r ∈ (List.finRange v).eraseIdx j ↔ r.val ≠ j := by
  rw [List.mem_eraseIdx_iff_getElem]
  constructor
  · rintro ⟨i,hi,hne,e⟩
    have hv : i = r.val := by simpa using congrArg Fin.val e
    exact hv ▸ hne
  · exact fun h => ⟨r.val,by simp,h,Fin.ext (by simp)⟩

theorem localSlots_mem {d b n : ℕ} {w : Fin d → ℕ} (sel : Fin b → Fin (targetOrder d n).length)
    (j : ℕ) (p : Port w) :
    p ∈ localSlots w sel j ↔ (∃ q, Chosen sel q = p.1) ∧ p.2.val ≠ j := by
  obtain ⟨g,i⟩ := p
  simp [localSlots,List.mem_sigma,rest_mem]

variable {d b k n : ℕ} (w : Fin d → ℕ) (total : ∑ g, w g = k)
    (sel : Fin b → Fin (targetOrder d n).length) (j : ℕ)

noncomputable def controlSlots : List (Port w) := externalSlots w n ++ localSlots w sel j

end
end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-width encoding of finite tape alphabets

Every source symbol occupies a nonempty block over the three-symbol tape
alphabet `Option Bool`. A source blank occupies an entirely blank block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet

structure Code (A : Type) where
  width : ℕ
  pos : 0 < width
  enc : A → Fin width → Option Bool
  dec : (Fin width → Option Bool) → A
  decode_encode : ∀ x, dec (enc x) = x

noncomputable def mark {A : Type} {n : ℕ} (e : A ≃ Fin n) (blank x : A)
    (i : Fin n) : Option Bool :=
  if e x ≠ e blank ∧ i = e x then some true else none

/-- An executable one-hot code given addresses for the source symbols. The
decoder scans for a marked position, returning the blank if none is present. -/
noncomputable def oneHot {A : Type} {n : ℕ} (e : A ≃ Fin n) (blank : A) : Code A where
  width := n
  pos := Nat.zero_lt_of_lt (e blank).isLt
  enc := mark e blank
  dec := fun bits =>
    (((List.finRange n).find? fun i => bits i == some true).map e.symm).getD blank
  decode_encode := by
    intro x
    cases h : (List.finRange n).find? (fun i => mark e blank x i == some true) with
    | none =>
      have hx : x = blank := by
        by_contra hx
        have hn := List.find?_eq_none.mp h (e x) (by simp)
        simp [mark, e.injective.ne hx] at hn
      simpa using hx.symm
    | some i =>
      have hi := List.find?_some h
      have he : i = e x := by
        by_contra hne
        simp [mark, hne] at hi
      simp [he]

@[simp] theorem oneHot_blank {A : Type} {n : ℕ} (e : A ≃ Fin n) (blank : A) :
    (oneHot e blank).enc blank = fun _ => none := by
  funext i
  simp [oneHot, mark]

namespace Code

/-- The cells occupied by one symbol, in increasing physical address order. -/
noncomputable def block {A : Type} (c : Code A) (x : A) : List (Option Bool) := List.ofFn (c.enc x)

/-- Concatenate the fixed-width blocks, preserving source order. -/
noncomputable def encodeList {A : Type} (c : Code A) (xs : List A) : List (Option Bool) :=
  xs.flatMap c.block

variable {A : Type} (c : Code A)

@[simp] theorem length_block (x : A) : (c.block x).length = c.width := by simp [block]

@[simp] theorem encodeList_nil : c.encodeList [] = [] := rfl

@[simp] theorem encodeList_cons (x : A) (xs : List A) :
    c.encodeList (x :: xs) = c.block x ++ c.encodeList xs := rfl

@[simp] theorem encodeList_append (xs ys : List A) :
    c.encodeList (xs ++ ys) = c.encodeList xs ++ c.encodeList ys := by simp [encodeList]

@[simp] theorem length_encodeList (xs : List A) :
    (c.encodeList xs).length = xs.length * c.width := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

end Code
end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Block contents on a bi-infinite physical tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A : Type} (c : Code A)

/-- Cellwise encoding across the entire two-sided tape, independent of head location. -/
noncomputable def SameCells (S : TM.Tape (Option Bool)) (T : TM.Tape A) : Prop :=
  ∀ (p : ℤ) (d : Fin c.width), S.absolute (p * c.width + d.val) = c.enc (T.absolute p) d

/-- At compiled instruction boundaries the head is at the first cell of the current block. -/
noncomputable def Represents (S : TM.Tape (Option Bool)) (T : TM.Tape A) : Prop :=
  S.pos = T.pos * c.width ∧ SameCells c S T

/-- After the first r writes the current virtual cell has a new prefix and its old suffix. -/
noncomputable def Written (S : TM.Tape (Option Bool)) (T : TM.Tape A) (a : A) (r : ℕ) : Prop :=
  ∀ (p : ℤ) (d : Fin c.width), S.absolute (p * c.width + d.val) =
    if p = T.pos ∧ d.val < r then c.enc a d else c.enc (T.absolute p) d

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetLoaded
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Whole-tape semantics of fixed-width symbol blocks

Absolute integer coordinates split into a source address and a physical
offset. A blank-preserving code agrees on both infinite blank tails of a
loaded tape as well as on the finite interval containing its data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Code

open IntegerMultiplication

variable {A : Type} (c : Code A)

/-- Offset of a physical cell within its block, including for negative coordinates. -/
noncomputable def offset (z : ℤ) : Fin c.width :=
  let wpos : 0 < (c.width : ℤ) := by exact_mod_cast c.pos
  ⟨(z % (c.width : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ wpos.ne')).mpr (Int.emod_lt_of_pos _ wpos)⟩

end CommonAlphabet.Code

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit physical controller for fixed-width alphabet blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

inductive Mode | write | align₁ | align₂

noncomputable abbrev Letters (w : ℕ) := Fin w → Option Bool

/-- The controller keeps just the finite source control state, the last tuple of read
symbols or actions, one in-block position and a finite read buffer. -/
inductive PC (A Q I : Type) (w : ℕ)
  | ready (q : Q) (a : I → A)
  | work (q : Q) (op : I → A × TM.Move) (mode : Mode) (j : Fin w)
  | readBlock (q : Q) (buf : I → Letters w) (j : Fin w)
  | rewind (q : Q) (a : I → A) (j : Fin w)

variable (c : Code A)
noncomputable def first : Fin c.width := ⟨0, c.pos⟩
noncomputable def emptyBuffer : I → Letters c.width := fun _ _ => none

/-- Either advance to the next cell index or switch phases at the end of the block. -/
noncomputable def atIndex {R : Type*} (w : ℕ) (inside : Fin w → R) (done : R) (j : ℕ) : R :=
  if hj : j < w then inside ⟨j, hj⟩ else done

noncomputable def turn₁ : TM.Move → TM.Move | .right => .stay | _ => .left
noncomputable def turn₂ : TM.Move → TM.Move | .left => .left | _ => .stay

noncomputable def hold (a : I → Option Bool) (moves : I → TM.Move) := fun i => (a i, moves i)

noncomputable def stash {w : ℕ} (buf : I → Letters w) (j : Fin w) (a : I → Option Bool) : I → Letters w :=
  fun i => Function.update (buf i) j (a i)

noncomputable def readStart (q : Q) : PC A Q I c.width := .readBlock q (emptyBuffer c) (first c)

noncomputable def rule (m : TM.Rule A Q I) : TM.Rule (Option Bool) (PC A Q I c.width) I
  | .ready q cached, a =>
    (m q cached).map fun (q',op) => (.work q' op .write (first c), hold a (fun _ => .stay))
  | .work q op .write j, _ =>
    some (atIndex _ (.work q op .write) (.work q op .align₁ (first c)) (j.val+1),
      fun i => (c.enc (op i).1 j, .right))
  | .work q op .align₁ j, a =>
    some (atIndex _ (.work q op .align₁) (.work q op .align₂ (first c)) (j.val+1),
      hold a (fun i => turn₁ (op i).2))
  | .work q op .align₂ j, a =>
    some (atIndex _ (.work q op .align₂) (readStart c q) (j.val+1),
      hold a (fun i => turn₂ (op i).2))
  | .readBlock q buf j, a =>
    let buf' := stash buf j a
    some (atIndex _ (.readBlock q buf') (.rewind q (fun i => c.dec (buf' i)) (first c)) (j.val+1),
      hold a (fun _ => .right))
  | .rewind q cached j, a =>
    some (atIndex _ (.rewind q cached) (.ready q cached) (j.val+1), hold a (fun _ => .left))

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSimulation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact physical trace of a block-serialized multitape machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A) (m : TM.Rule A Q I)

noncomputable abbrev PhysicalTapes (I : Type) := I → TM.Tape (Option Bool)

noncomputable def boundary (x : TM.Config A Q I) (S : PhysicalTapes I) : TM.Config (Option Bool) (PC A Q I c.width) I :=
  ⟨.ready x.pc (fun i => (x.tape i).view 0), S⟩

noncomputable def initial (x : TM.Config A Q I) (S : PhysicalTapes I) : TM.Config (Option Bool) (PC A Q I c.width) I :=
  ⟨readStart c x.pc, S⟩

noncomputable def clock (n : ℕ) := 2*c.width + (1+5*c.width)*n

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabet
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common-alphabet execution of a fixed-tape candidate

A finite source alphabet occupies nonempty blocks over the common physical alphabet
`Option Bool`. All input words are encoded in order and all parts of a source blank
block are physically blank. The simulation uses exactly the original tape indices.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

noncomputable def loadedConfig {G R : Type} (q : R) (blank : G) (s : I → List G) : TM.Config G R I :=
  ⟨q, fun i => TM.Tape.loaded blank (s i)⟩

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single tape measures the unsigned distance of an arbitrary physical head -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

noncomputable def flip : Move → Move | .left => .right | .right => .left | .stay => .stay

noncomputable def foldMove (atOrigin neg : Bool) (d : Move) : Move :=
  if atOrigin then match d with | .stay => .stay | _ => .right
  else if neg then flip d else d

noncomputable def foldSign (atOrigin neg : Bool) (d : Move) :=
  if atOrigin then match d with | .left => true | _ => false else neg

noncomputable def toward (neg : Bool) : Move := if neg then .right else .left

/-- Location on the chosen side of the origin at unsigned distance `n`. -/
noncomputable def side (neg : Bool) (n : ℕ) : ℤ := if neg then -(n:ℤ) else n

@[simp] theorem side_step (neg : Bool) (n : ℕ) :
    side neg (n+1)+(toward neg).shift = side neg n := by
  cases neg <;> simp [side,toward,Move.shift]

end CommonAlphabet.Align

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

structure Cell (A F : Type) where
  val : A
  fixed : F
  origin : Bool
  leftEnd : Bool
  rightEnd : Bool

variable {A F : Type}

/-- Tape with absolute contents `f` and absolute head coordinate `p`. -/
noncomputable def atHead {C : Type} (p : ℤ) (f : ℤ → C) : Tape C :=
  ⟨p, fun i => f (p + i)⟩

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlign
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Following the absolute distance of a head with one physical tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type}

inductive Phase (Q : Type)
  | boot | run (q : Q) (neg : Bool) | rewind (neg : Bool) | done
  deriving Fintype

noncomputable def banks {X : Type} (old : I → X) (extra : X) : Option I → X
  | none => extra | some i => old i

noncomputable def mark (blank marker : A) (p : ℤ) := if p = 0 then marker else blank

noncomputable def counter (blank marker : A) (n : ℕ) : Tape A := Reset.atHead n (mark blank marker)

noncomputable def initial (x : Config A Q I) (blank : A) : Config A (Phase Q) (Option I) :=
  ⟨.boot, banks x.tape (Tape.loaded blank [])⟩

noncomputable def running (out : I) (blank marker : A) (neg : Bool) (x : Config A Q I) :
    Config A (Phase Q) (Option I) :=
  ⟨.run x.pc neg,banks x.tape (counter blank marker (x.tape out).pos.natAbs)⟩

noncomputable def rule [DecidableEq A] [DecidableEq I] (out : I) (blank marker : A) (entry : Q)
    (m : Rule A Q I) : Rule A (Phase Q) (Option I) := fun q h =>
  let stationary := fun i => (h (some i),Move.stay)
  let here := decide (h none = marker)
  match q with
  | .boot => some (.run entry false, banks stationary (marker,.stay))
  | .run old neg => match m old (fun i => h (some i)) with
    | none => some (.rewind neg, banks stationary (h none,.stay))
    | some (q',o) =>
      let d := (o out).2
      some (.run q' (foldSign here neg d), banks o (h none,foldMove here neg d))
  | .rewind neg =>
    if here then some (.done, banks stationary (blank,.stay))
    else some (.rewind neg, banks
      (fun i => (h (some i), if i=out then toward neg else .stay)) (h none,.left))
  | .done => none

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignRewind
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning the physical output head and clearing its distance counter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq I]

/-- Reposition just the designated output head over the original absolute contents. -/
noncomputable def outputAt (out : I) (x : Config A Q I) (p : ℤ) (i : I) : Tape A :=
  if i = out then Reset.atHead p (x.tape out).absolute else x.tape i

noncomputable def ret (out : I) (blank marker : A) (neg : Bool) (x : Config A Q I) (n : ℕ) :
    Config A (Phase Q) (Option I) :=
  ⟨.rewind neg, banks (outputAt out x (side neg n)) (counter blank marker n)⟩

noncomputable def final (out : I) (blank : A) (x : Config A Q I) : Config A (Phase Q) (Option I) :=
  ⟨.done, banks (outputAt out x 0) (Tape.loaded blank [])⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact logical checkpoints of the folded-distance machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq A] [DecidableEq I]

noncomputable def Known (out : I) (x : Config A Q I) (neg : Bool) :=
  (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0)

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Visited space of a folded follower and a return to the origin

Mapping every address on the designated tape to its absolute value covers the
follower head. A rewind that moves the two heads toward zero remains in these
same sets of addresses. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

variable {A B Q R I : Type}

/-- The lifted control can leave the other heads parked while the designated
head and its folded copy travel back toward zero. -/
structure Tracks (out : I) (v : Config A Q I) (z : Config B R (Option I)) : Prop where
  parked : ∀ i, i ≠ out → (z.tape (some i)).pos = (v.tape i).pos
  output_lo : min 0 (v.tape out).pos ≤ (z.tape (some out)).pos
  output_hi : (z.tape (some out)).pos ≤ max 0 (v.tape out).pos
  follower_lo : 0 ≤ (z.tape none).pos
  follower_hi : (z.tape none).pos ≤ ((v.tape out).pos.natAbs : ℤ)

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetExpand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Expanding a physical input stream into fixed-width alphabet blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Expand
open IntegerMultiplication TM
variable {A B : Type}

/-- The public source occupies tape `false`. The destination is tape `true`. -/
inductive Phase (A : Type) (w : ℕ)
  | scan | emit (x : A) (j : Fin w) | back | skip (j : Fin w) | done
  deriving Fintype

noncomputable def pair {T : Type} (src dst : T) : Bool → T
  | false => src | true => dst

noncomputable def rule (c : Code A) (parse : B → Option A) (put : Option Bool → B) :
    Rule B (Phase A c.width) Bool := fun q h =>
  let unchanged q' (s d : Move) := some (q', pair (h false,s) (h true,d))
  match q with
  | .scan => match parse (h false) with
    | none => unchanged .back .left .stay
    | some x => unchanged (.emit x (first c)) .right .stay
  | .emit x j => some (atIndex _ (.emit x) .scan (j.val+1),
      pair (h false,.stay) (put (c.enc x j),.right))
  | .back => match parse (h false) with
    | none => unchanged .done .right .stay
    | some _ => unchanged (.skip (first c)) .left .stay
  | .skip j => unchanged (atIndex _ .skip .back (j.val+1)) .stay .left
  | .done => none

/-- Absolute contents of a finite word, including the two blank rays. -/
noncomputable def word (blank : B) (xs : List B) := (Tape.loaded blank xs).absolute

noncomputable def marked (blank : B) (xs : List B) (n : ℕ) (p : ℤ) :=
  if p < n then word blank xs p else blank

@[simp] theorem marked_zero (blank : B) (xs : List B) :
    marked blank xs 0 = fun _ => blank := by
  funext p
  cases p <;> simp [marked, word, Tape.absolute, Tape.loaded]

noncomputable def cfg {P : Type} (q : P) (s d : ℤ) (f g : ℤ → B) : Config B P Bool :=
  ⟨q,pair (Reset.atHead s f) (Reset.atHead d g)⟩

end CommonAlphabet.Expand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

inductive Phase (w : ℕ)
  | scan (buf : Letters w) (j : Fin w)
  | emit (bit : Option Bool)
  | back (j : Fin w)
  | prev
  | done
deriving Fintype

variable {A B : Type} (c : Code A)

noncomputable def start : Phase c.width := .scan (fun _ => none) (first c)

noncomputable def ops (s d : B × Move) : Bool → B × Move
  | false => s
  | true => d

/-- Source digits and literal output symbols can have separate embeddings in
the common physical alphabet. `isBlank` is only inspected on the output. -/
noncomputable def rule (digit : B → Option Bool) (decode : A → Option Bool) (bit : Bool → B)
    (isBlank : B → Bool) : Rule B (Phase c.width) Bool := fun q h =>
  let go (q' : Phase c.width) (x y : Move) :=
    some (q', ops (h false,x) (h true,y))
  match q with
  | .scan buf j =>
    let buf' := Function.update buf j (digit (h false))
    go (atIndex _ (.scan buf') (.emit (decode (c.dec buf'))) (j.val + 1)) .right .stay
  | .emit (some b) => some (start c, ops (h false,.stay) (bit b,.right))
  | .emit none => go (.back (first c)) .stay .left
  | .back j => go (atIndex _ .back .prev (j.val + 1)) .left .stay
  | .prev =>
    if isBlank (h true) then go .done .stay .right else go (.back (first c)) .stay .left
  | .done => none

noncomputable def tapes (f g : ℤ → B) (p h : ℤ) : Bool → Tape B
  | false => Reset.atHead p f
  | true => Reset.atHead h g

noncomputable def config {w : ℕ} (q : Phase w) (f g : ℤ → B) (p h : ℤ) : Config B (Phase w) Bool :=
  ⟨q, tapes f g p h⟩

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space fences on simulated multitape steps

A fence attaches two read-only bits to each symbol. At an endpoint an outward move
of any head causes the whole attempted transition to abort. The aborted state is
distinguishable from an ordinary halt. The test is performed by finite control
on the symbols under the physical heads and costs one transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Fence

open IntegerMultiplication TM

variable {A Q I : Type}

/-- Finite marker tracks read by the guard, in left-end, right-end order. -/
noncomputable abbrev Symbol (A : Type) := A × Bool × Bool

noncomputable def bits (lo hi p : ℤ) : Bool × Bool := (decide (p = lo), decide (p = hi))

noncomputable def markedTape (lo hi : ℤ) (x : Tape A) : Tape (Symbol A) :=
  ⟨x.pos, fun k => (x.view k, bits lo hi (x.pos + k))⟩

/-- The flag in the larger state is set precisely on an aborted transition. -/
noncomputable def marked (lo hi : I → ℤ) (aborted : Bool) (x : Config A Q I) :
    Config (Symbol A) (Bool × Q) I :=
  ⟨(aborted, x.pc), fun i => markedTape (lo i) (hi i) (x.tape i)⟩

noncomputable def permits (b : Bool × Bool) : Move → Bool
  | .left => !b.1
  | .stay => true
  | .right => !b.2

/-- A legal step copies the two endpoint bits before moving. An illegal one
only raises the flag, leaving every symbol and head unchanged. -/
noncomputable def guard [Fintype I] (m : Rule A Q I) : Rule (Symbol A) (Bool × Q) I :=
  fun (aborted, q) heads => if aborted then none else do
    let (q', ops) ← m q (fun i => (heads i).1)
    if ∀ i, permits (heads i).2 (ops i).2 = true then
      some ((false, q'), fun i => (((ops i).1, (heads i).2), (ops i).2))
    else
      some ((true, q), fun i => (heads i, Move.stay))

@[simp] theorem aborted_halts [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    (x : Config A Q I) : advance (guard m) (marked lo hi true x) = none := rfl

end Uniform.Fence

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

noncomputable abbrev Cell (A : Type) := A × Bool × Bool

noncomputable def plain {A : Type} (a : A) : Cell A := (a, false, false)

inductive Control
  | scan (right : Bool)
  | rewind (right : Bool)
  | done
  deriving DecidableEq, Fintype

noncomputable def tapeAt {S : Type} (f : ℤ → S) (p : ℤ) : Tape S :=
  ⟨p, fun j => f (p + j)⟩

@[simp] theorem tapeAt_read {S : Type} (f : ℤ → S) (p : ℤ) :
    (tapeAt f p).view 0 = f p := by simp [tapeAt]

end Uniform.FenceInit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterFrontier
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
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

/-- At steady-state instruction boundaries the physical control is in the left
summand. The right summand remembers which endpoints to set at the new heads. -/
noncomputable abbrev Control (Q I : Type) := Q ⊕ (Q × (I → Bool × Bool))

noncomputable def carry (d : Move) (c : Cell A F) : Bool × Bool :=
  match d with
  | .left => (c.leftEnd, false)
  | .stay => (false, false)
  | .right => (false, c.rightEnd)

noncomputable def depart (v : A) (d : Move) (c : Cell A F) : Cell A F :=
  match d with
  | .left => {c with val := v, leftEnd := false}
  | .stay => {c with val := v}
  | .right => {c with val := v, rightEnd := false}

noncomputable def arrive (b : Bool × Bool) (c : Cell A F) : Cell A F :=
  {c with leftEnd := c.leftEnd || b.1, rightEnd := c.rightEnd || b.2}

/-- A physical finite-control wrapper for any deterministic multitape rule. -/
noncomputable def rule (m : Rule A Q I) : Rule (Cell A F) (Control Q I) I
  | .inl q, h => (m q fun i => (h i).val).map fun (q', ops) =>
    (.inr (q', fun i => carry (ops i).2 (h i)),
      fun i => (depart (ops i).1 (ops i).2 (h i), (ops i).2))
  | .inr (q, b), h => some (.inl q, fun i => (arrive (b i) (h i), .stay))

/-- Canonical representation of a data tape and its visited interval. -/
noncomputable def tape (fixed : ℤ → F) (origin lo hi : ℤ) (t : Tape A) : Tape (Cell A F) :=
  ⟨t.pos, fun k => ⟨t.view k, fixed (t.pos + k), decide (t.pos + k = origin),
    decide (t.pos + k = lo), decide (t.pos + k = hi)⟩⟩

noncomputable def config (fixed : I → ℤ → F) (origin lo hi : I → ℤ) (x : Config A Q I) :
    Config (Cell A F) (Control Q I) I :=
  ⟨.inl x.pc, fun i => tape (fixed i) (origin i) (lo i) (hi i) (x.tape i)⟩

@[simp] theorem halt_iff (m : Rule A Q I) (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    (x : Config A Q I) :
    advance (rule m) (config fixed origin lo hi x) = none ↔ advance m x = none := by
  simp [advance, rule, config, tape]

end Frontier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective routing for the literal input and output adapters

Each route has an executable partial inverse. An operation on a tape outside
the route writes back its current symbol and leaves its head still.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM

structure Route (I J : Type) where
  index : I ↪ J
  localIndex : J → Option I
  exactIndex : ∀ i j, localIndex j = some i ↔ index i = j

namespace Route
variable {A Q I J D : Type} (r : Route I J)

noncomputable def put (localData : I → D) (other : J → D) (j : J) : D :=
  ((r.localIndex j).map localData).getD (other j)

noncomputable def rule (m : Rule A Q I) : Rule A Q J := fun q read =>
  (m q (read ∘ r.index)).map (fun (q',op) => (q',r.put op (fun j => (read j,.stay))))

end Route

noncomputable abbrev Index (I : Type) := Bool ⊕ I

/-- Two dedicated literal tapes flank the original machine's tape bank. -/
noncomputable def store {I D : Type} (input output : D) (core : I → D) : Index I → D
  | .inl false => input
  | .inl true => output
  | .inr i => core i

variable {I : Type} [DecidableEq I]

noncomputable def inputRoute (inp : I) : Route Bool (Index I) where
  index := ⟨fun b => if b then .inr inp else .inl false, by intro a b h; cases a <;> cases b <;> simp_all⟩
  localIndex
    | .inl false => some false
    | .inr j => if j = inp then some true else none
    | _ => none
  exactIndex := by
    intro b j
    change _ ↔ (if b then Sum.inr inp else Sum.inl false) = j
    cases b <;> rcases j with (b | i)
    all_goals first | cases b <;> simp | by_cases he : i = inp <;> (simp [he] <;> solve_by_elim [Ne.symm])

noncomputable def outputRoute (out : I) : Route Bool (Index I) where
  index := ⟨fun b => if b then .inl true else .inr out, by intro a b h; cases a <;> cases b <;> simp_all⟩
  localIndex
    | .inl true => some true
    | .inr j => if j = out then some false else none
    | _ => none
  exactIndex := by
    intro b j
    change _ ↔ (if b then Sum.inl true else Sum.inr out) = j
    cases b <;> rcases j with (b | i)
    all_goals first | cases b <;> simp | by_cases he : i = out <;> (simp [he] <;> solve_by_elim [Ne.symm])

noncomputable def coreRoute (I : Type) : Route I (Index I) where
  index := Function.Embedding.inr
  localIndex := Sum.elim (fun _ => none) some
  exactIndex := by intro i j; cases j <;> simp [eq_comm]

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def encode (b a : A) : Option A := if a = b then none else some a

@[simp] theorem encode_getD (b a : A) : (encode b a).getD b = a := by
  by_cases h : a = b <;> simp [encode,h]

noncomputable def rule (b : I → A) (m : Rule A Q I) : Rule (Option A) Q I := fun q h =>
  (m q (fun i => (h i).getD (b i))).map fun (q',o) =>
    (q', fun i => (encode (b i) (o i).1, (o i).2))

end Uniform.CommonBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common alphabet with literal input bits, separator, and blank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Public
open IntegerMultiplication TM

/-- The public tape has four letters. The reserved fourth letter separates the two input words. -/
noncomputable abbrev Letter := Option (Option Bool)

noncomputable def bit (b : Bool) : Letter := some (some b)
noncomputable def sep : Letter := some none
noncomputable def emb := Uniform.CommonBlank.encode (none : Option Bool)

@[simp] theorem emb_none : emb none = none := rfl
@[simp] theorem emb_some (b : Bool) : emb (some b) = bit b := by cases b <;> rfl

noncomputable def parse {A : Type} (varBit : Bool → A) (varSep : A) : Letter → Option A
  | none => none | some none => some varSep | some (some b) => some (varBit b)

end CommonAlphabet.Public

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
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

/-- Symbols in both read-only program copies. -/
inductive Tag (A I : Type) where
  | origin
  | row
  | branch (read : I → A) (op : Option (I → A × TM.Move))
  | tick
  | endCode

/-- Finite control of the two-copy interpreter. -/
inductive Phase
  | seek | dest | skip | rewind
  deriving DecidableEq

noncomputable abbrev Letter (A I : Type) := A ⊕ Tag A I
noncomputable abbrev Index (I : Type) := I ⊕ Bool
noncomputable abbrev PC := Bool × Phase

/-- A ROM pointer addresses a literal physical cell. -/
noncomputable def atCell (s : ℤ → Tag A I) (p : ℤ) : TM.Tape (Letter A I) :=
  ⟨p, fun d => .inr (s (p+d))⟩

noncomputable def dataCell (t : TM.Tape A) : TM.Tape (Letter A I) :=
  ⟨t.pos, fun d => .inl (t.view d)⟩

/-- The active program copy is selected by `side`. Both copies persist. -/
noncomputable def conf (s : ℤ → Tag A I) (d : I → TM.Tape A)
    (side : Bool) (phase : Phase) (p q : ℤ) :
    TM.Config (Letter A I) PC (Index I) :=
  ⟨(side,phase), fun
    | .inl i => dataCell (d i)
    | .inr b => atCell s (if b = side then p else q)⟩

noncomputable def readData (blank : A) (v : Index I → Letter A I) (i : I) :=
  match v (.inl i) with
  | .inl a => a
  | .inr _ => blank

noncomputable def tagAt (v : Index I → Letter A I) (b : Bool) : Tag A I :=
  match v (.inr b) with
  | .inl _ => .endCode
  | .inr t => t

noncomputable def heads (c : TM.Config (Letter A I) PC (Index I)) :=
  fun i => (c.tape i).view 0

@[simp] theorem read_conf (blank : A) (s : ℤ → Tag A I) (d : I → TM.Tape A)
    (b : Bool) (f : Phase) (p q : ℤ) :
    readData blank (heads (conf s d b f p q)) = fun i => (d i).view 0 := rfl

@[simp] theorem tag_conf (s : ℤ → Tag A I) (d : I → TM.Tape A)
    (b j : Bool) (f : Phase) (p q : ℤ) :
    tagAt (heads (conf s d b f p q)) j = s (if j = b then p else q) := by
  simp [tagAt, heads, conf, atCell]

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts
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

/-- Encode the simultaneous tape actions in the branch tag. -/
noncomputable def commands (step : Option (Fin m × (I → A × TM.Move))) : Option (I → A × TM.Move) :=
  step.map Prod.snd

/-- A halted branch has no destination. -/
noncomputable def target (step : Option (Fin m × (I → A × TM.Move))) : ℕ :=
  (step.map (fun p => p.1.val)).getD 0

noncomputable def entryCode (machine : TM.Rule A (Fin m) I) (q : Fin m) (read : I → A) :
    List (Tag A I) :=
  let step := machine q read
  .branch read (commands step) :: List.replicate (target step) .tick

noncomputable def rowCode (machine : TM.Rule A (Fin m) I) (reads : List (I → A)) (q : Fin m) :
    List (Tag A I) := .row :: reads.flatMap (entryCode machine q)

/-- All ROM cells outside the finite image read as end markers. -/
noncomputable def fetch (code : List (Tag A I)) : ℤ → Tag A I
  | .ofNat i => code[i]?.getD .endCode
  | .negSucc _ => .endCode

@[simp] theorem fetch_at_split (before after : List (Tag A I)) (x : Tag A I) :
    fetch (before ++ x :: after) before.length = x := by
  simp [fetch]

/-- Rows strictly preceding a given state's row. -/
noncomputable def beforeRows (machine : TM.Rule A (Fin m) I) (reads : List (I → A)) (q : Fin m) :=
  ((List.finRange m).take q.val).flatMap (rowCode machine reads)

/-- The literal row address at which the next simulated instruction begins. -/
noncomputable def rowAddress (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) (q : Fin m) :=
  (beforeRows machine rs q).length + 1

@[simp] theorem rowAddress_first (machine : TM.Rule A (Fin m) I) (rs : List (I → A))
    (hm : 0 < m) : rowAddress machine rs ⟨0,hm⟩ = 1 := by
  simp [rowAddress,beforeRows]

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoad
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def romWord (blank : A) (code : List (Tag A I)) (p : ℤ) : TM.Tape (Letter A I) :=
  ⟨p, fun k => (TM.Tape.loaded (.inl blank) (code.map Sum.inr)).view (p+k)⟩

noncomputable def loadedConf (blank : A) (code : List (Tag A I)) (d : I → TM.Tape A)
    (side : Bool) (phase : Phase) (p q : ℤ) :
    TM.Config (Letter A I) PC (Index I) :=
  ⟨(side,phase), fun
    | .inl i => dataCell (d i)
    | .inr b => romWord blank code (if b = side then p else q)⟩

end Universal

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

/-- Run the first machine until it halts, then start the second at `entry`. -/
noncomputable def rule (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R) : TM.Rule A (Q ⊕ R) I
  | .inl q, read =>
    match m q read with
    | some (q', op) => some (.inl q', op)
    | none => some (.inr entry, fun i => (read i, .stay))
  | .inr r, read => (n r read).map (fun (r', op) => (.inr r', op))

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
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

inductive Control where
  | copy | rewind | done
  deriving DecidableEq

noncomputable def issue (v : Index I → Letter A I) (ctrl : Control) (m n : Move)
    (next : Letter A I) : Option (Control × (Index I → Letter A I × Move)) :=
  some (ctrl, fun
    | .inl i => (v (.inl i), .stay)
    | .inr false => (v (.inr false), m)
    | .inr true => (next, n))

/-- Configuration with data heads frozen and independently positioned ROM heads. -/
noncomputable def state (ctrl : Control) (d : I → Tape A) (src dst : Tape (Letter A I)) :
    Config (Letter A I) Control (Index I) :=
  ⟨ctrl, fun
    | .inl i => dataCell (d i)
    | .inr false => src
    | .inr true => dst⟩

/-- The source head is at the first row, the other head is ready for a jump. -/
noncomputable def ready (blank : A) (code : List (Tag A I)) (d : I → Tape A) :=
  state .done d (romWord blank code 1) (romWord blank code 0)

@[simp] theorem ready_tapes (blank : A) (code : List (Tag A I)) (d : I → Tape A) :
    (ready blank code d).tape = (loadedConf blank code d false .seek 1 0).tape := by
  funext i
  cases i with
  | inl j => rfl
  | inr j => cases j <;> rfl

end Universal.Loader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single physical rule for expansion, simulation and compaction

The dedicated public input and output heads are parked throughout simulation.
The two adapters use the designated input and output tapes of the core. Each
change of phase consumes a physical transition. All rules operate on the same
four-letter alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM
open Public (Letter)

variable {A I Q : Type} [DecidableEq I]

noncomputable abbrev Control (A Q : Type) (w : ℕ) := (Expand.Phase A w ⊕ Q) ⊕ Compact.Phase w

noncomputable def entry (A Q : Type) (w : ℕ) : Control A Q w := .inl (.inl .scan)

noncomputable def digit : Letter → Option Bool := Option.join

@[simp] theorem digit_emb (d : Option Bool) : digit (Public.emb d) = d := by
  cases d <;> rfl

noncomputable def machine (c : Code A) (srcBit : Bool → A) (srcSep : A) (decode : A → Option Bool)
    (inp out : I) (core : Rule Letter Q I) (q : Q) : Rule Letter (Control A Q c.width) (Index I) :=
  let expand := (inputRoute inp).rule (Expand.rule c (Public.parse srcBit srcSep) Public.emb)
  let middle := (coreRoute I).rule core
  let compact := (outputRoute out).rule (Compact.rule c digit decode Public.bit Option.isNone)
  TapeSequence.rule (TapeSequence.rule expand middle q) compact (Compact.start c)

noncomputable def rawWord (x y : List Bool) : List Letter := x.map Public.bit ++ Public.sep :: y.map Public.bit

noncomputable def srcWord (srcBit : Bool → A) (srcSep : A) (x y : List Bool) : List A :=
  x.map srcBit ++ srcSep :: y.map srcBit

noncomputable def load {D : Type} (inp : I) (empty input : D) : I → D :=
  Function.update (fun _ => empty) inp input

noncomputable def publicLoad (x y : List Bool) : Index I → Tape Letter :=
  store (Tape.loaded none (rawWord x y)) (Tape.loaded none []) (fun _ => Tape.loaded none [])

noncomputable def coreLoad (c : Code A) (srcBit : Bool → A) (srcSep : A) (inp : I) (x y : List Bool) : I → Tape Letter :=
  load inp (Tape.loaded none []) (Tape.loaded none ((c.encodeList (srcWord srcBit srcSep x y)).map Public.emb))

noncomputable def expandSteps (w : ℕ) (x y : List Bool) := 2*(w+1)*(x.length+1+y.length)+2

noncomputable def compactSteps (w : ℕ) (z : List Bool) := 2*((w+1)*(z.length+1))

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramReindex
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first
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

variable {A Q R I : Type}

/-- Relabel only the finite control, keeping the alphabet, tape indices and actions. -/
noncomputable def rule (e : Q ≃ R) (m : TM.Rule A Q I) : TM.Rule A R I :=
  fun q read => (m (e.symm q) read).map fun op => (e op.1, op.2)

@[simp] theorem inverse_rule (e : Q ≃ R) (m : TM.Rule A Q I) : rule e.symm (rule e m) = m := by
  funext q r
  simp [rule]
  cases m q r <;> simp

end Universal.Reindex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetNumbering
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numbering for the serialized control and its input rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

/-- An explicit enumeration, available to the code generator in both directions. -/
structure CNumbering (T : Type) where
  size : ℕ
  equiv : T ≃ Fin size

namespace CNumbering

variable {G H : Type}

noncomputable def fin (n : ℕ) : CNumbering (Fin n) := ⟨n,Equiv.refl _⟩

noncomputable def sum (g : CNumbering G) (h : CNumbering H) : CNumbering (Sum G H) :=
  ⟨_,(Equiv.sumCongr g.equiv h.equiv).trans finSumFinEquiv⟩

noncomputable def prod (g : CNumbering G) (h : CNumbering H) : CNumbering (G × H) :=
  ⟨_,(Equiv.prodCongr g.equiv h.equiv).trans finProdFinEquiv⟩

noncomputable def arrow (g : CNumbering G) (h : CNumbering H) : CNumbering (G → H) :=
  ⟨_,(Equiv.arrowCongr g.equiv h.equiv).trans finFunctionFinEquiv⟩

noncomputable def all (g : CNumbering G) : List G := (List.finRange g.size).map g.equiv.symm

theorem mem_all (g : CNumbering G) (x : G) : x ∈ g.all :=
  List.mem_map.mpr ⟨g.equiv x, by simp, g.equiv.symm_apply_apply _⟩

noncomputable def ternary : CNumbering (Option Bool) :=
  ⟨3, { toFun := fun | none => 0 | some false => 1 | some true => 2
        invFun := ![none, some false, some true]
        left_inv := by rintro (_ | (_ | _)) <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }⟩

noncomputable def move : CNumbering TM.Move :=
  ⟨3, { toFun := fun | .left => 0 | .stay => 1 | .right => 2
        invFun := ![.left, .stay, .right]
        left_inv := by intro x; cases x <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }⟩

noncomputable def mode : CNumbering Mode :=
  ⟨3, { toFun := fun | .write => 0 | .align₁ => 1 | .align₂ => 2
        invFun := ![.write, .align₁, .align₂]
        left_inv := by intro x; cases x <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }⟩

noncomputable def phases (w : ℕ) : PC A Q I w ≃
    (Q × (I → A)) ⊕ (Q × (I → A × TM.Move) × Mode × Fin w) ⊕
    (Q × (I → Letters w) × Fin w) ⊕ (Q × (I → A) × Fin w) where
  toFun
    | .ready q a => .inl (q,a)
    | .work q o m j => .inr (.inl (q,o,m,j))
    | .readBlock q b j => .inr (.inr (.inl (q,b,j)))
    | .rewind q a j => .inr (.inr (.inr (q,a,j)))
  invFun
    | .inl (q,a) => .ready q a
    | .inr (.inl (q,o,m,j)) => .work q o m j
    | .inr (.inr (.inl (q,b,j))) => .readBlock q b j
    | .inr (.inr (.inr (q,a,j))) => .rewind q a j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨q,a⟩ | ⟨q,o,m,j⟩ | ⟨q,b,j⟩ | ⟨q,a,j⟩) <;> rfl

/-- Product, function and sum numberings give a computable row address for every
possible state, including in-progress reads and writes. -/
noncomputable def controller (a : CNumbering A) (q : CNumbering Q) (i : CNumbering I) (w : ℕ) :
    CNumbering (PC A Q I w) :=
  let pos := fin w
  let cached := i.arrow a
  let actions := i.arrow (a.prod move)
  let buffer := i.arrow (pos.arrow ternary)
  let body := (q.prod cached).sum ((q.prod (actions.prod (mode.prod pos))).sum
    ((q.prod (buffer.prod pos)).sum (q.prod (cached.prod pos))))
  ⟨body.size, (phases w).trans body.equiv⟩

end CNumbering
end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublicNumbering
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructive row addresses for the public input and output adapters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.CNumbering

variable {A M J : Type}

/-- Transport row addresses through an explicitly given equivalence. -/
noncomputable def ofEquiv {X Y : Type} (e : X ≃ Y) (y : CNumbering Y) : CNumbering X :=
  ⟨y.size,e.trans y.equiv⟩

noncomputable def bool : CNumbering Bool := ⟨2,finTwoEquiv.symm⟩

noncomputable def option {X : Type} (x : CNumbering X) : CNumbering (Option X) :=
  ⟨x.size+1, (Equiv.optionCongr x.equiv).trans (finSuccEquiv x.size).symm⟩

/-- The four public letters, including the separator in the extra `some none` cell. -/
noncomputable def publicLetter : CNumbering (Option (Option Bool)) := option ternary

noncomputable def expandEquiv (w : ℕ) :
    Expand.Phase A w ≃ Option (Option (Option ((A × Fin w) ⊕ Fin w))) where
  toFun
    | .scan => none
    | .back => some none
    | .done => some (some none)
    | .emit x j => some (some (some (.inl (x,j))))
    | .skip j => some (some (some (.inr j)))
  invFun
    | none => .scan
    | some none => .back
    | some (some none) => .done
    | some (some (some (.inl (x,j)))) => .emit x j
    | some (some (some (.inr j))) => .skip j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | (_ | (_ | (⟨x,j⟩ | j)))) <;> rfl

noncomputable def expand (a : CNumbering A) (w : ℕ) : CNumbering (Expand.Phase A w) :=
  ofEquiv (expandEquiv w) ((((a.prod (fin w)).sum (fin w)).option).option.option)

noncomputable def compactEquiv (w : ℕ) :
    Compact.Phase w ≃ Option (Option (((Letters w) × Fin w) ⊕ (Option Bool) ⊕ Fin w)) where
  toFun
    | .prev => none
    | .done => some none
    | .scan bits j => some (some (.inl (bits,j)))
    | .emit bit => some (some (.inr (.inl bit)))
    | .back j => some (some (.inr (.inr j)))
  invFun
    | none => .prev
    | some none => .done
    | some (some (.inl (bits,j))) => .scan bits j
    | some (some (.inr (.inl bit))) => .emit bit
    | some (some (.inr (.inr j))) => .back j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | (_ | (⟨bits,j⟩ | bit | j))) <;> rfl

noncomputable def compact (w : ℕ) : CNumbering (Compact.Phase w) :=
  let pos := fin w
  let bits := pos.arrow ternary
  ofEquiv (compactEquiv w) (((bits.prod pos).sum (ternary.sum pos)).option.option)

noncomputable def alignEquiv (Q : Type) : Align.Phase Q ≃ Option (Option ((Q × Bool) ⊕ Bool)) where
  toFun
    | .boot => none
    | .done => some none
    | .run q neg => some (some (.inl (q,neg)))
    | .rewind neg => some (some (.inr neg))
  invFun
    | none => .boot
    | some none => .done
    | some (some (.inl (q,neg))) => .run q neg
    | some (some (.inr neg)) => .rewind neg
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | (_ | (⟨q,b⟩ | b))) <;> rfl

noncomputable def align {Q : Type} (q : CNumbering Q) : CNumbering (Align.Phase Q) :=
  ofEquiv (alignEquiv Q) (((q.prod bool).sum bool).option.option)

/-- Physical input and output heads accompany the candidate's tape bank. -/
noncomputable def publicIndex (j : CNumbering J) : CNumbering (Bool ⊕ J) := bool.sum j

/-- Row addresses of the expansion, candidate run, and compaction in sequence. -/
noncomputable def pipeline (a : CNumbering A) (m : CNumbering M) (w : ℕ) :
    CNumbering ((Expand.Phase A w ⊕ M) ⊕ Compact.Phase w) :=
  ((expand a w).sum m).sum (compact w)

end CommonAlphabet.CNumbering

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublicAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Public serialization with a charged and physically aligned output interface -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Public
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

/-- The simulator's only additional tape is the folded output-distance counter. -/
noncomputable def alignedRule (c : Code A) (m : Rule A Q I) (out : I) (q : Q) :=
  Align.rule out (none : Letter) sep (readStart c q)
    (Uniform.CommonBlank.rule (fun _ : I => (none : Option Bool)) (CommonAlphabet.rule c m))

end CommonAlphabet.Public

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineSource
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a variable-alphabet source with literal binary I/O

The program table depends on the finite source machine and its enumerations.
The two literal input words and the result are run data. One auxiliary head
repositions the designated output before the two-tape compactor reads it.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM
open Public (Letter)

variable {A I Q : Type} [DecidableEq I]

/-- The source machine receives its unexpanded input on its designated tape. -/
noncomputable def sourceLoad (srcBit : Bool → A) (srcSep : A) (inp : I) (x y : List Bool) : I → List A :=
  load inp [] (srcWord srcBit srcSep x y)

noncomputable abbrev SourceControl (A Q I : Type) (w : ℕ) := Control A (Align.Phase (PC A Q I w)) w

noncomputable def sourceEntry (A Q I : Type) (w : ℕ) : SourceControl A Q I w :=
  entry A (Align.Phase (PC A Q I w)) w

/-- The compiled candidate on the common public alphabet before interpretation. -/
noncomputable def sourceMachine (c : Code A) (srcBit : Bool → A) (srcSep : A) (decode : A → Option Bool)
    (inp out : I) (m : Rule A Q I) (q : Q) : Rule Letter (SourceControl A Q I c.width) (Index (Option I)) :=
  machine c srcBit srcSep decode (some inp) (some out) (Public.alignedRule c m out q) .boot

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterfly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-precision direct Walsh butterfly

The odd selected address bit is treated by addition and subtraction on paired
records, followed by multiplication by a dyadic approximation to `1 / √2`.
The guard on the input is the full allowance at an internal layer boundary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- The two branches of a butterfly, before the common normalization. -/
noncomputable def butterflySum {R : Type*} [AddGroup R] (negative : Bool) (x y : R) : R :=
  if negative then x - y else x + y

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRational
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational width matrices of a realized column operator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

noncomputable section

/-- Retract the standard inclusion of rational matrix entries into ℂ. -/
noncomputable def rationalPart : ℂ → ℚ := Function.invFun (algebraMap ℚ ℂ)

theorem rationalPart_cast (q : ℚ) : rationalPart (algebraMap ℚ ℂ q) = q :=
  Function.leftInverse_invFun (algebraMap ℚ ℂ).injective q

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelCyclotomicCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executable coefficient vectors for the binary repair algebra

For `d = 2^a`, the coefficients of a reduced polynomial modulo `X^d + 1`
form a vector of `d` signed dyadics. Multiplication wraps high exponents
back into the vector and changes their sign. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CyclotomicCode

/-- Use the core implementation on signed dyadic numbers for all ring operations. -/
scoped instance instCommRingDyadic_solutions : CommRing Dyadic :=
  Function.Injective.commRing Dyadic.toRat (fun _ _ h => Dyadic.toRat_inj.mp h)
    (by rfl) (by rfl) Dyadic.toRat_add Dyadic.toRat_mul Dyadic.toRat_neg Dyadic.toRat_sub
    (by intro n x; change (n * x).toRat = _; simp)
    (by intro n x; change (n * x).toRat = _; simp)
    (by simp) (by simp) (by simp)

scoped instance instNontrivialDyadic_solutions : Nontrivial Dyadic := ⟨⟨0, 1, by decide⟩⟩

/-- Encode a normalized dyadic by its odd signed significand and signed precision. -/
scoped instance instEncodableDyadic_solutions : Encodable Dyadic :=
  Encodable.ofLeftInjection
    (fun x => match x with
      | .zero => (0, 0)
      | .ofOdd n k _ => (n, k))
    (fun (nk : ℤ × ℤ) => some (Dyadic.ofIntWithPrec nk.1 nk.2)) (by
      intro x
      cases x with
      | zero => rfl
      | ofOdd n k hn => simp [Dyadic.ofOdd_eq_ofIntWithPrec])

/-- The abstract extension used by the Hermite proof. -/
noncomputable abbrev Extension (a : ℕ) := OAI.LinearAlgebra.FiniteFourier.PrimeCyclotomicExtension (-1 : Dyadic) 2 a

/-- Signed coefficients indexed by the powers strictly below the modulus degree. -/
noncomputable abbrev Coeffs (a : ℕ) := Fin (2 ^ a) → Dyadic

noncomputable abbrev root (a : ℕ) : Extension a := OAI.LinearAlgebra.FiniteFourier.primeCyclotomicRoot (-1 : Dyadic) 2 a

theorem root_pow (a : ℕ) : (root a) ^ (2 ^ a) = -1 := by
  simpa only [map_neg, map_one] using OAI.LinearAlgebra.FiniteFourier.primeCyclotomicRoot_pow (p := 2) (-1 : Dyadic) a

noncomputable abbrev basis (a : ℕ) := OAI.LinearAlgebra.FiniteFourier.primeCyclotomicBasis (-1 : Dyadic) (p := 2) a

theorem basis_eq (a : ℕ) (i : Fin (2^a)) : basis a i = root a ^ i.val := by
  simp only [basis, OAI.LinearAlgebra.FiniteFourier.primeCyclotomicBasis, Module.Basis.reindex_apply,
    PowerBasis.basis_eq_pow]
  rfl

/-- Interpretation is bijective. In particular equality of abstract cyclotomic
coefficients can be decided by comparing the dyadic vectors. -/
noncomputable def eval (a : ℕ) : Coeffs a ≃ₗ[Dyadic] Extension a := (basis a).equivFun.symm

theorem eval_sum (a : ℕ) (x : Coeffs a) :
    eval a x = ∑ i, algebraMap Dyadic (Extension a) (x i) * root a ^ i.val := by
  simp only [eval, Module.Basis.equivFun_symm_apply, basis_eq, Algebra.smul_def]

/-- Negacyclic convolution of two signed dyadic coefficient vectors. -/
noncomputable def times (a : ℕ) (x y : Coeffs a) (k : Fin (2 ^ a)) : Dyadic :=
  ∑ i, ∑ j, if (i.val + j.val) % (2 ^ a) = k.val then
    (if i.val + j.val < 2 ^ a then x i * y j else -(x i * y j)) else 0

theorem root_add (a : ℕ) (i j : Fin (2^a)) :
    root a ^ (i.val + j.val) =
      (if i.val + j.val < 2^a then 1 else -1) * root a ^ ((i.val + j.val) % 2^a) := by
  split_ifs with h
  · simp [Nat.mod_eq_of_lt h]
  · have h₂ := i.isLt
    have h₃ := j.isLt
    have hle : 2^a ≤ i.val + j.val := by omega
    have hlt : i.val + j.val - 2^a < 2^a := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
    calc
      root a ^ (i.val + j.val) =
        root a ^ (2^a + (i.val + j.val - 2^a)) := by rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, root_pow]

theorem eval_times (a : ℕ) (x y : Coeffs a) :
    eval a (times a x y) = eval a x * eval a y := by
  rw [eval_sum, eval_sum, eval_sum]
  simp only [times, map_sum, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ k : Fin (2 ^ a),
          algebraMap Dyadic (Extension a)
            (if (i.val+j.val) % (2^a) = k.val then
               (if i.val+j.val < 2^a then x i*y j else -(x i*y j)) else 0) *
            root a ^ k.val := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      let k₀ : Fin (2^a) := ⟨(i.val + j.val) % (2^a), Nat.mod_lt _ (by positivity)⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [k₀, ↓reduceIte]
        rw [show algebraMap Dyadic (Extension a) (x i) * root a ^ i.val *
              (algebraMap Dyadic (Extension a) (y j) * root a ^ j.val) =
              algebraMap Dyadic (Extension a) (x i * y j) * root a ^ (i.val + j.val) by
          rw [map_mul, pow_add]; ring, root_add]
        split_ifs <;> simp
      · intro k _ hne
        have : (i.val+j.val) % 2^a ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · simp

/-- Concrete coefficient ring. Its multiplication is the signed wraparound
convolution above, while addition and subtraction act coordinatewise. -/
@[ext] structure Number (a : ℕ) where
  coeffs : Coeffs a
deriving DecidableEq

namespace Number

variable {a : ℕ}

noncomputable instance instEncodable : Encodable (Number a) :=
  Encodable.ofEquiv (Coeffs a) ⟨Number.coeffs, Number.mk, fun _ => rfl, fun _ => rfl⟩

/-- Include a dyadic constant in the degree-zero coefficient. -/
noncomputable def ofBase (a : ℕ) (r : Dyadic) : Number a :=
  ⟨fun i => if i.val = 0 then r else 0⟩

/-- The vector and abstract extension have the same coefficients. -/
noncomputable def value (x : Number a) : Extension a := eval a x.coeffs

theorem value_injective : Function.Injective (value (a := a)) := by
  intro x y h
  exact Number.ext ((eval a).injective h)

theorem value_ofBase (r : Dyadic) : value (ofBase a r) = algebraMap Dyadic (Extension a) r := by
  rw [value, eval_sum]
  let i₀ : Fin (2 ^ a) := ⟨0, by positivity⟩
  rw [Finset.sum_eq_single i₀]
  · simp [ofBase, i₀]
  · intro k _ hk
    have h : k.val ≠ 0 := fun h => hk (Fin.ext h)
    dsimp only [ofBase]
    simp only [h, ↓reduceIte, map_zero, zero_mul]
  · simp

noncomputable instance instZero : Zero (Number a) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (Number a) := ⟨ofBase a 1⟩
noncomputable instance instAdd : Add (Number a) := ⟨fun x y => ⟨x.coeffs + y.coeffs⟩⟩
noncomputable instance instMul : Mul (Number a) := ⟨fun x y => ⟨times a x.coeffs y.coeffs⟩⟩
noncomputable instance instSub : Sub (Number a) := ⟨fun x y => ⟨x.coeffs - y.coeffs⟩⟩
noncomputable instance instNeg : Neg (Number a) := ⟨fun x => ⟨- x.coeffs⟩⟩
noncomputable instance instSMulNat : SMul ℕ (Number a) := ⟨fun n x => ⟨n • x.coeffs⟩⟩
noncomputable instance instSMulInt : SMul ℤ (Number a) := ⟨fun n x => ⟨n • x.coeffs⟩⟩
noncomputable instance instPowNat : Pow (Number a) ℕ := ⟨fun x n => npowRec n x⟩
noncomputable instance instNatCast : NatCast (Number a) := ⟨fun n => ofBase a n⟩
noncomputable instance instIntCast : IntCast (Number a) := ⟨fun n => ofBase a n⟩

theorem value_one : value (1 : Number a) = 1 := (value_ofBase 1).trans (map_one _)
theorem value_mul (x y : Number a) : value (x*y) = value x * value y :=
  eval_times a x.coeffs y.coeffs

noncomputable instance instCommRing : CommRing (Number a) :=
  fast_instance% Function.Injective.commRing value value_injective
    ((eval a).map_zero) value_one
    (fun x y => (eval a).map_add x.coeffs y.coeffs) value_mul
    (fun x => (eval a).map_neg x.coeffs) (fun x y => (eval a).map_sub x.coeffs y.coeffs)
    (fun n x => map_nsmul (eval a) n x.coeffs) (fun n x => map_zsmul (eval a) n x.coeffs)
    (by
      intro x n
      induction n with
      | zero => exact value_one.trans (pow_zero _).symm
      | succ n ih =>
        change value (x^n * x) = _
        rw [value_mul, ih, pow_succ])
    (fun n => (value_ofBase (n : Dyadic)).trans (map_natCast _ n))
    (fun n => (value_ofBase (n : Dyadic)).trans (map_intCast _ n))

/-- Coefficient vectors form a computable presentation of the entire
localized cyclotomic algebra. -/
noncomputable def ringEquiv (a : ℕ) : Number a ≃+* Extension a where
  toFun := value
  invFun r := ⟨(eval a).symm r⟩
  left_inv x := Number.ext ((eval a).symm_apply_apply x.coeffs)
  right_inv r := (eval a).apply_symm_apply r
  map_mul' := value_mul
  map_add' x y := (eval a).map_add x.coeffs y.coeffs

noncomputable instance instNontrivial : Nontrivial (Number a) := by
  let := OAI.LinearAlgebra.FiniteFourier.primeCyclotomicExtension_nontrivial (p := 2) (-1 : Dyadic) a
  exact (ringEquiv a).symm.injective.nontrivial

/-- The indeterminate is the second basis vector, except in the degree-one
extension where it equals `-1`. -/
noncomputable def generator (a : ℕ) : Number a :=
  if 1 < 2^a then ⟨fun i => if i.val = 1 then 1 else 0⟩ else -1

theorem generator_value : (ringEquiv a) (generator a) = root a := by
  by_cases hd : 1 < 2^a
  · let i₁ : Fin (2^a) := ⟨1, hd⟩
    change eval a (generator a).coeffs = _
    simp only [eval_sum, generator, hd, ↓reduceIte]
    rw [Finset.sum_eq_single i₁]
    · simp [i₁]
    · intro k _ hne
      have h : k.val ≠ 1 := fun h => hne (Fin.ext h)
      simp only [h, ↓reduceIte, map_zero, zero_mul]
    · simp
  · simp only [generator, hd, ↓reduceIte, map_neg, map_one]
    have he : 2^a = 1 := by have := pow_pos (by decide : 0 < 2) a; omega
    simpa only [he, pow_one] using (root_pow a).symm

noncomputable def half (a : ℕ) : Number a := ofBase a (Dyadic.ofIntWithPrec 1 1)

theorem half_two : half a * 2 = 1 := by
  apply (ringEquiv a).injective
  rw [map_mul, map_ofNat, map_one]
  change value (ofBase a _) * 2 = _
  rw [value_ofBase, ← map_ofNat (algebraMap Dyadic (Extension a)) 2, ← map_mul]
  have h : Dyadic.ofIntWithPrec 1 1 * 2 = 1 := by decide
  rw [h, map_one]

/-- Enumerating powers of the generator gives the invertible Vandermonde
differences used to construct a finite binary repair table. -/
theorem node_differences {W : ℕ} (hW : W ≤ 2^(a+1)) :
    Pairwise fun i j : Fin W => IsUnit (generator a ^ i.val - generator a ^ j.val) := by
  have hu : IsUnit (2 : Dyadic) :=
    isUnit_iff_exists_inv'.mpr ⟨Dyadic.ofIntWithPrec 1 1, by decide⟩
  have hs : ∑ i ∈ Finset.range 2, (-1 : Dyadic)^i = 0 := by simp
  have h := OAI.LinearAlgebra.FiniteFourier.primeCyclotomicNodes_pairwise_of_sum
    (ζ := (-1 : Dyadic)) (p := 2) a hu (by simp) hs hW
  intro i j hij
  have hv := (h hij).map (ringEquiv a).symm.toRingHom
  have hgen : (ringEquiv a).symm (root a) = generator a :=
    (ringEquiv a).symm_apply_eq.mpr generator_value.symm
  simpa only [map_sub, map_pow, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    ← hgen, root] using hv

end Number
end CyclotomicCode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilDescent
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev Coord (a : ℕ) := Fin (2 ^ a)

/-- Coefficient of input component `j` in output component `k` after
multiplication by `r` modulo `X^(2^a) + 1`. -/
noncomputable def scalarBlock (r : Number a) (k j : Coord a) : Dyadic :=
  if (k-j).val + j.val < 2 ^ a then r.coeffs (k-j) else -r.coeffs (k-j)

/-- Entrywise expansion of an extension matrix to a dyadic matrix. -/
noncomputable def flatten (M : Matrix I J (Number a)) : Matrix (I × Coord a) (J × Coord a) Dyadic :=
  fun k j => scalarBlock (M k.1 j.1) k.2 j.2

noncomputable def unpack (x : I → Number a) (p : I × Coord a) : Dyadic := (x p.1).coeffs p.2

noncomputable def pack (x : I × Coord a → Dyadic) (i : I) : Number a := ⟨fun j => x (i,j)⟩

@[simp] theorem pack_unpack (x : I → Number a) : pack (unpack x) = x := rfl
@[simp] theorem unpack_pack (x : I × Coord a → Dyadic) : unpack (pack x) = x := rfl

end PencilDescent

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilDyadicMix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical row numbers and dyadic coefficients for a binary pencil

The mix instruction numbers every basis component of every extension input
and output separately. Its table has a signed integer numerator and a natural
binary fractional width at each entry. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilDyadicMix

open CyclotomicCode PencilDescent KernelPass Matrix
open scoped CyclotomicCode

variable {a A i o : ℕ} {I O : Type*}

/-- Finite physical row numbering, with contiguous basis components per input. -/
noncomputable def rowEquiv (a : ℕ) (e : I ≃ Fin i) : I × Coord a ≃ Fin (i * 2^a) :=
  (e.prodCongr (Equiv.refl _)).trans finProdFinEquiv

end PencilDyadicMix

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

open OAI.LinearAlgebra.FiniteFourier CyclotomicCode Matrix

noncomputable abbrev Signature (m : ℕ) := Fin m → ZMod 2

end PencilSearch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform search for a normalized template

A candidate includes its own arity, number of rows and complete finite
instruction list. A bounded parser enumerates all candidates by one natural
number. The strict recursive-call inequality for a positive rational
exponent is tested by integer powering. Semantic correctness at all widths
is tested by rational transfer matrices.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

namespace Candidate

theorem calls_lt_iff {num den A W s : ℕ} (hd : 0 < den) (hw : 0 < W) :
    s ^ den < W ^ den * A ^ num ↔
      (s : ℝ) / W < (A : ℝ)^((num : ℝ)/den) := by
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  have hd' : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← pow_lt_pow_iff_left₀ (n := den) (by positivity : 0 ≤ (s : ℝ)/W)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hd.ne', div_pow,
    div_lt_iff₀ (pow_pos hw' _), ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    div_mul_cancel₀ _ hd', Real.rpow_natCast, mul_comm]
  exact_mod_cast Iff.rfl

end Candidate
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassLabelBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def groupIndex (e : L ≃ Fin N) (w : ℕ) : L × Fin w ≃ Fin (N*w) :=
  (e.prodCongr (.refl _)).trans finProdFinEquiv

/-- Apply the same row numbering separately in the left and right check banks. -/
noncomputable def doubleIndex (e : L × Fin i ≃ Fin K) : L × Fin (i+i) ≃ Fin (K+K) :=
  ((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans ((e.sumCongr e).trans finSumFinEquiv))

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilSpectralTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Keep the two check banks consecutive, including all basis components of
a check in the same bank. -/
noncomputable def checkEquiv (a s : ℕ) :
    (Fin s ⊕ Fin s) × Coord a ≃ Fin (s*2^a + s*2^a) :=
  (Equiv.sumProdDistrib _ _ _).trans ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)

@[simp] theorem checkEquiv_left (i : Fin s) (k : Coord a) :
    checkEquiv a s (.inl i,k) = Fin.castAdd _ (finProdFinEquiv (i,k)) := rfl

@[simp] theorem checkEquiv_right (i : Fin s) (k : Coord a) :
    checkEquiv a s (.inr i,k) = Fin.natAdd _ (finProdFinEquiv (i,k)) := rfl

end PencilDyadicMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableAddressLeaves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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


noncomputable def rangeProduct (n : ℕ) (f : ℕ → KernelComputableDyadic.Code) : KernelComputableDyadic.Code :=
  n.rec KernelComputableDyadic.one (fun k t => KernelComputableDyadic.mul t (f k))

theorem value_rangeProduct (n : ℕ) (f : ℕ → KernelComputableDyadic.Code) :
    KernelComputableDyadic.value (rangeProduct n f) = ∏ k : Fin n, KernelComputableDyadic.value (f k.val) := by
  induction n with
  | zero => simp [rangeProduct]
  | succ n ih => rw [Fin.prod_univ_castSucc]; simpa only [rangeProduct, Nat.rec_add_one,
      KernelComputableDyadic.value_mul, Fin.val_castSucc, Fin.val_last] using congrArg (· * KernelComputableDyadic.value (f n)) ih

noncomputable def signBit (s t a : ℕ) : ℕ :=
  ((bitAt s a 0 * bitAt t a 0) % 2 + (bitAt s a 1 * bitAt t a 1) % 2) % 2

noncomputable def pairCode (s t a : ℕ) : KernelComputableDyadic.Code := if signBit s t a = 0 then KernelComputableDyadic.half else KernelComputableDyadic.negHalf

noncomputable def localChild (A a s t : ℕ) : KernelComputableDyadic.Code :=
  if ∀ z < A, z = a ∨ pairAt s z = pairAt t z then pairCode s t a else KernelComputableDyadic.zero

noncomputable def child (A h a y x : ℕ) : KernelComputableDyadic.Code :=
  rangeProduct h (fun c => localChild A a (letter A y c) (letter A x c))

noncomputable def target (A h b i y x : ℕ) : KernelComputableDyadic.Code :=
  if i = b then rangeProduct h (fun c => rangeProduct A
    (fun a => pairCode (letter A y c) (letter A x c) a)) else KernelComputableDyadic.zero

variable {X : Type*} [Primcodable X]

theorem primrec_rangeProduct {n : X → ℕ} {f : X → ℕ → KernelComputableDyadic.Code} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => rangeProduct (n x) (f x)) :=
  Primrec.nat_rec' hn (Primrec.const KernelComputableDyadic.one) (KernelComputableDyadic.primrec_mul.comp (Primrec.snd.comp Primrec.snd)
    (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂

theorem primrec_pairCode {s t a : X → ℕ} (hs : Primrec s) (ht : Primrec t) (ha : Primrec a) :
    Primrec (fun x => pairCode (s x) (t x) (a x)) := by
  have bit (j : ℕ) := Primrec.nat_mod.comp (Primrec.nat_mul.comp (primrec_bitAt hs ha (Primrec.const j))
    (primrec_bitAt ht ha (Primrec.const j))) (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp (bit 0) (bit 1))
    (Primrec.const 2)) (Primrec.const 0)) (Primrec.const KernelComputableDyadic.half) (Primrec.const KernelComputableDyadic.negHalf)

theorem primrec_localChild {N a s t : X → ℕ} (hN : Primrec N) (ha : Primrec a)
    (hs : Primrec s) (ht : Primrec t) : Primrec (fun x => localChild (N x) (a x) (s x) (t x)) := by
  have cond : PrimrecRel (fun (z : ℕ) (x : X) => z = a x ∨ pairAt (s x) z = pairAt (t x) z) :=
    (Primrec.eq.comp Primrec.fst (ha.comp Primrec.snd)).or
      (Primrec.eq.comp (primrec_pairAt (hs.comp Primrec.snd) Primrec.fst)
        (primrec_pairAt (ht.comp Primrec.snd) Primrec.fst))
  exact Primrec.ite ((cond.forall_mem_list.comp (Primrec.list_range.comp hN) Primrec.id).of_eq (by simp)) (primrec_pairCode hs ht ha) (Primrec.const KernelComputableDyadic.zero)

theorem primrec_child {A h a y x : X → ℕ} (hA : Primrec A) (hh : Primrec h)
    (ha : Primrec a) (hy : Primrec y) (hx : Primrec x) :
    Primrec (fun u => child (A u) (h u) (a u) (y u) (x u)) :=
  primrec_rangeProduct hh ((primrec_localChild (hA.comp Primrec.fst) (ha.comp Primrec.fst)
    (primrec_letter (hA.comp Primrec.fst) (hy.comp Primrec.fst) Primrec.snd)
    (primrec_letter (hA.comp Primrec.fst) (hx.comp Primrec.fst) Primrec.snd)).to₂)

end KernelComputableAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableWidthCheck
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def volume (A h : ℕ) := (4^A)^h

theorem volume_pos (A h : ℕ) : 0 < volume A h := by unfold volume; positivity

noncomputable def entryMatches (A W h : ℕ) (t : Table) (r c : ℕ) : Prop :=
  let V := volume A h
  KernelComputableDyadic.equal (entry (W*V) t r c)
    (KernelComputableAddress.target A h (r/V) (c/V) (r%V) (c%V)) = true

noncomputable instance instDecidableEntryMatches (A W h : ℕ) (t : Table) (r c : ℕ) : Decidable (entryMatches A W h t r c) :=
  inferInstanceAs (Decidable (_ = true))

noncomputable def matrixMatches (A W h : ℕ) (t : Table) : Prop :=
  ∀ r < W*volume A h, ∀ c < W*volume A h, entryMatches A W h t r c

/-- Test the entire finite range of child widths. -/
noncomputable def allWidths (A W bound : ℕ) (tableAt : ℕ → Table) : Prop :=
  ∀ h < bound+1, matrixMatches A W h (tableAt h)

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

noncomputable abbrev Raw := ℕ × List Op

noncomputable def check (num den A : ℕ) (s : Shape) (u : ℕ → Table) : Prop :=
  5 ≤ A ∧ 2 ≤ s.1.1 ∧ s.1.2 = s.1.1 ∧
  s.2.1^den < s.1.1^den*A^num ∧ allWidths A s.1.1 s.2.2 u

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableMatrixBlock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel row-bank composition on encoded dyadic matrices

A parallel plan concatenates the row banks, while retaining the same address
numbering inside each row. Its matrix has two diagonal blocks whose strides
are the sizes of the corresponding input banks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableMatrix

open KernelComputableDyadic

/-- Assemble a direct sum, with all four dimensions measured in scalar entries. -/
noncomputable def block (rowsL rowsR colsL colsR : ℕ) (x y : Table) : Table :=
  make (rowsL + rowsR) (colsL + colsR) fun r c =>
    if r < rowsL then (if c < colsL then entry colsL x r c else zero)
    else if c < colsL then zero else entry colsR y (r - rowsL) (c - colsL)

@[simp] theorem block_length (o u i j : ℕ) (xs ys : Table) :
    (block o u i j xs ys).length = (o+u)*(i+j) := make_length ..

variable {α : Type*} [Primcodable α]

theorem primrec_block {o u i j : α → ℕ} {xs ys : α → Table}
    (ho : Primrec o) (hu : Primrec u) (hi : Primrec i) (hj : Primrec j)
    (hx : Primrec xs) (hy : Primrec ys) :
    Primrec fun a => block (o a) (u a) (i a) (j a) (xs a) (ys a) := by
  unfold block
  apply primrec_make (Primrec.nat_add.comp ho hu) (Primrec.nat_add.comp hi hj)
  have hr : Primrec (fun p : α × ℕ × ℕ => p.2.1) := Primrec.fst.comp .snd
  have hc : Primrec (fun p : α × ℕ × ℕ => p.2.2) := Primrec.snd.comp .snd
  exact Primrec.ite (Primrec.nat_lt.comp hr (ho.comp .fst))
    (Primrec.ite (Primrec.nat_lt.comp hc (hi.comp .fst))
      (primrec_entry (hi.comp .fst) (hx.comp .fst) hr hc) (.const zero))
    (Primrec.ite (Primrec.nat_lt.comp hc (hi.comp .fst)) (.const zero)
      (primrec_entry (hj.comp .fst) (hy.comp .fst)
        (Primrec.nat_sub.comp hr (ho.comp .fst)) (Primrec.nat_sub.comp hc (hi.comp .fst))))

theorem slot_lt {k n : ℕ} (r : Fin k) (v : Fin n) : r.val*n + v.val < k*n :=
  calc
    r.val*n + v.val < r.val*n + n := Nat.add_lt_add_left v.isLt _
    _ = (r.val+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ r.isLt

end KernelComputableMatrix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableMatrixProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableMatrix.block_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serial composition of encoded dyadic matrices

A product entry sums the products over every intermediate row and address.
All dimensions and both tables are ordinary input data for this evaluator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableMatrix

open KernelComputableDyadic

noncomputable def product (rows inner cols : ℕ) (left right : Table) : Table :=
  make rows cols fun r c =>
    sum ((List.range inner).map fun j => mul (entry inner left r j) (entry cols right j c))

variable {X : Type*} [Primcodable X]

theorem primrec_product {rows inner cols : X → ℕ} {left right : X → Table}
    (hrows : Primrec rows) (hinner : Primrec inner) (hcols : Primrec cols)
    (hleft : Primrec left) (hright : Primrec right) :
    Primrec fun x => product (rows x) (inner x) (cols x) (left x) (right x) := by
  apply primrec_make hrows hcols
  apply primrec_sum.comp
  apply Primrec.list_map (Primrec.list_range.comp (hinner.comp Primrec.fst))
  unfold Primrec₂
  apply primrec_mul.comp
  · exact primrec_entry (hinner.comp (Primrec.fst.comp Primrec.fst))
      (hleft.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  · exact primrec_entry (hcols.comp (Primrec.fst.comp Primrec.fst))
      (hright.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))

theorem range_sum (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]

theorem value_entry_product {rows inner cols r c : ℕ} (left right : Table)
    (hr : r < rows) (hc : c < cols) :
    value (entry cols (product rows inner cols left right) r c) =
      ∑ j : Fin inner, value (entry inner left r j) * value (entry cols right j c) := by
  rw [product, entry_make _ hr hc, value_sum, List.map_map, range_sum]
  simp

/-- Matrix multiplication with arbitrary finite row and address numberings. -/
theorem represents_product {O J I : Type*} [Fintype J] {rows inner cols : ℕ}
    (eo : O ≃ Fin rows) (ej : J ≃ Fin inner) (ei : I ≃ Fin cols)
    (M : Matrix O J ℚ) (N : Matrix J I ℚ) (left right : Table)
    (hl : ∀ r j, value (entry inner left (eo r) (ej j)) = M r j)
    (hr : ∀ j c, value (entry cols right (ej j) (ei c)) = N j c) (r : O) (c : I) :
    value (entry cols (product rows inner cols left right) (eo r) (ei c)) = (M * N) r c := by
  rw [value_entry_product left right (eo r).isLt (ei c).isLt, Matrix.mul_apply]
  symm
  apply Fintype.sum_equiv ej
  intro j
  rw [hl, hr]

/-- Index of the corresponding pair in row-major order. The address
enumeration can be the native base-four address encoding at any width. -/
noncomputable def bankEquiv {Y : Type*} {n : ℕ} (b : ℕ) (e : Y ≃ Fin n) : Fin b × Y ≃ Fin (b*n) :=
  ((Equiv.refl (Fin b)).prodCongr e).trans finProdFinEquiv

theorem bankEquiv_val {Y : Type*} {n b : ℕ} (e : Y ≃ Fin n) (p : Fin b × Y) :
    (bankEquiv b e p).val = p.1.val * n + (e p.2).val := by
  change (e p.2).val + n * p.1.val = _
  ac_rfl

/-- Row-bank form used by serial template instructions. The intermediate
matrix dimension is the number of work rows times the address count. -/
theorem represents_bank_product {Y : Type*} [Fintype Y] {rows inner cols n : ℕ} (e : Y ≃ Fin n)
    (M : Matrix (Fin rows × Y) (Fin inner × Y) ℚ) (N : Matrix (Fin inner × Y) (Fin cols × Y) ℚ)
    (left right : Table)
    (hl : Represents (inner*n) (bankIndex e) (bankIndex e) left M)
    (hr : Represents (cols*n) (bankIndex e) (bankIndex e) right N) :
    Represents (cols*n) (bankIndex e) (bankIndex e)
      (product (rows*n) (inner*n) (cols*n) left right) (M * N) := by
  intro r c
  simpa only [bankIndex, bankEquiv_val] using represents_product (bankEquiv rows e) (bankEquiv inner e)
    (bankEquiv cols e) M N left right (by simpa only [Represents, bankIndex, bankEquiv_val] using hl)
    (by simpa only [Represents, bankIndex, bankEquiv_val] using hr) r c

end KernelComputableMatrix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableAddressXor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform arithmetic reindexing for a binary XOR pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableAddress
open KernelPass Finset

noncomputable def assemble (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b^i

theorem assemble_eq {b n : ℕ} (v : Fin n → Fin b) (f : ℕ → ℕ)
    (hf : ∀ k : Fin n, f k.val = (v k).val) :
    assemble b n f = (finFunctionFinEquiv v).val := by
  rw [assemble, ← Fin.sum_univ_eq_sum_range, finFunctionFinEquiv_apply]
  simp [hf]

noncomputable def changeBit (a b t r j : ℕ) : ℕ :=
  if a ≠ b ∧ r = a then (bitAt t r j + bitAt t b j) % 2 else bitAt t r j

noncomputable def changeColumn (A a b t : ℕ) : ℕ :=
  assemble 4 A fun r => assemble 2 2 fun j => changeBit a b t r j

noncomputable def xorAddress (A h a b x : ℕ) : ℕ :=
  assemble (4^A) h (fun c => changeColumn A a b (letter A x c))

noncomputable def xorEntry (A h a b y x : ℕ) : KernelComputableDyadic.Code :=
  if y = xorAddress A h a b x then KernelComputableDyadic.one else KernelComputableDyadic.zero

variable {X : Type*} [Primcodable X]

theorem primrec_assemble {b n : X → ℕ} {f : X → ℕ → ℕ}
    (hb : Primrec b) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => assemble (b x) (n x) (f x)) :=
  primrec_rangeSum hn (Primrec.nat_mul.comp hf (primrec_pow (hb.comp Primrec.fst) Primrec.snd)).to₂

theorem primrec_changeBit {a b t r j : X → ℕ} (ha : Primrec a) (hb : Primrec b) (ht : Primrec t)
    (hr : Primrec r) (hj : Primrec j) : Primrec (fun x => changeBit (a x) (b x) (t x) (r x) (j x)) :=
  Primrec.ite ((Primrec.eq.comp ha hb).not.and (Primrec.eq.comp hr ha))
    (Primrec.nat_mod.comp (Primrec.nat_add.comp (primrec_bitAt ht hr hj) (primrec_bitAt ht hb hj))
      (Primrec.const 2)) (primrec_bitAt ht hr hj)

theorem primrec_changeColumn {A a b t : X → ℕ} (hA : Primrec A) (ha : Primrec a) (hb : Primrec b)
    (ht : Primrec t) : Primrec (fun x => changeColumn (A x) (a x) (b x) (t x)) := by
  have inner := primrec_assemble (Primrec.const 2) (Primrec.const 2)
    (primrec_changeBit ((ha.comp Primrec.fst).comp Primrec.fst)
    ((hb.comp Primrec.fst).comp Primrec.fst) ((ht.comp Primrec.fst).comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact primrec_assemble (Primrec.const 4) hA inner.to₂

theorem primrec_xorAddress {A h a b t : X → ℕ} (hA : Primrec A) (hh : Primrec h)
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec (fun x => xorAddress (A x) (h x) (a x) (b x) (t x)) :=
  primrec_assemble (primrec_pow (Primrec.const 4) hA) hh
    (primrec_changeColumn (hA.comp Primrec.fst) (ha.comp Primrec.fst) (hb.comp Primrec.fst)
      (primrec_letter (hA.comp Primrec.fst) (ht.comp Primrec.fst) Primrec.snd)).to₂

theorem primrec_xorEntry {A h a b y x : X → ℕ} (hA : Primrec A) (hh : Primrec h)
    (ha : Primrec a) (hb : Primrec b) (hy : Primrec y) (hx : Primrec x) :
    Primrec (fun t => xorEntry (A t) (h t) (a t) (b t) (y t) (x t)) :=
  Primrec.ite (Primrec.eq.comp hy (primrec_xorAddress hA hh ha hb hx))
    (Primrec.const _) (Primrec.const _)

end KernelComputableAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableRelation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relational correctness of the numerical prefix interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

variable {σ τ : Type*}

theorem getD_rel {R : σ → τ → Prop} {s : List σ} {t : List τ}
    (hs : List.Forall₂ R s t) {u : σ} {v : τ} (hd : R u v) (n : ℕ) :
    R (s.getD n u) (t.getD n v) := by
  induction hs generalizing n with
  | nil => simpa [List.getD] using hd
  | cons ha _ ih =>
    cases n with
    | zero => exact ha
    | succ n => exact ih n

theorem Algebra.parse_rel {a : Algebra σ} {b : Algebra τ} (R : σ → τ → Prop)
    (h₀ : R a.empty b.empty) (h₁ : ∀ op, R (a.leaf op) (b.leaf op))
    (h₂ : ∀ p q s t, R p s → R q t → R (a.seq p q) (b.seq s t))
    (h₃ : ∀ p q s t, R p s → R q t → R (a.parallel p q) (b.parallel s t))
    (ops : List Op) : R (a.parse ops) (b.parse ops) := by
  have hl : List.Forall₂ R (ops.foldr a.step []) (ops.foldr b.step []) := by
    induction ops with
    | nil => exact .nil
    | cons op ops ih =>
      simp only [List.foldr_cons, Algebra.step]
      split_ifs
      · exact .cons (h₂ _ _ _ _ (getD_rel ih h₀ 0) (getD_rel ih h₀ 1)) (List.forall₂_drop 2 ih)
      · exact .cons (h₃ _ _ _ _ (getD_rel ih h₀ 0) (getD_rel ih h₀ 1)) (List.forall₂_drop 2 ih)
      · exact .cons (h₁ op) ih
  exact getD_rel hl h₀ 0

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableComposite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive-recursive execution of raw template descriptions at one width

The stack stores inferred row counts together with dense dyadic matrices.
The numeric and typed interpreters both map an invalid serial composition to
the empty bank. The evaluator therefore has semantics for every instruction list. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open KernelComputableMatrix KernelComputableAddress

noncomputable abbrev State := Shape × Table

noncomputable def stackSeq (n : ℕ) (l r : State) : State :=
  (Shape.seq l.1 r.1,
    if r.1.1.2 = l.1.1.1 then
      product (l.1.1.2*n) (l.1.1.1*n) (r.1.1.1*n) l.2 r.2 else [])

noncomputable def stackParallel (n : ℕ) (l r : State) : State :=
  (Shape.parallel l.1 r.1,
    block (l.1.1.2*n) (r.1.1.2*n) (l.1.1.1*n) (r.1.1.1*n) l.2 r.2)

theorem primrec_stackSeq {X : Type*} [Primcodable X] {n : X → ℕ} {l r : X → State}
    (hn : Primrec n) (hl : Primrec l) (hr : Primrec r) :
    Primrec fun x => stackSeq (n x) (l x) (r x) := by
  have sl := Primrec.fst.comp hl
  have sr := Primrec.fst.comp hr
  have li := Primrec.fst.comp (Primrec.fst.comp sl)
  have lo := Primrec.snd.comp (Primrec.fst.comp sl)
  have ri := Primrec.fst.comp (Primrec.fst.comp sr)
  have ro := Primrec.snd.comp (Primrec.fst.comp sr)
  exact (Shape.primrec_seq.comp sl sr).pair (Primrec.ite (Primrec.eq.comp ro li)
    (primrec_product (Primrec.nat_mul.comp lo hn) (Primrec.nat_mul.comp li hn) (Primrec.nat_mul.comp ri hn)
      (Primrec.snd.comp hl) (Primrec.snd.comp hr)) (.const []))

theorem primrec_stackParallel {X : Type*} [Primcodable X] {n : X → ℕ} {l r : X → State}
    (hn : Primrec n) (hl : Primrec l) (hr : Primrec r) :
    Primrec fun x => stackParallel (n x) (l x) (r x) := by
  have sl := Primrec.fst.comp hl
  have sr := Primrec.fst.comp hr
  have li := Primrec.fst.comp (Primrec.fst.comp sl)
  have lo := Primrec.snd.comp (Primrec.fst.comp sl)
  have ri := Primrec.fst.comp (Primrec.fst.comp sr)
  have ro := Primrec.snd.comp (Primrec.fst.comp sr)
  exact (Shape.primrec_parallel.comp sl sr).pair (primrec_block (Primrec.nat_mul.comp lo hn)
    (Primrec.nat_mul.comp ro hn) (Primrec.nat_mul.comp li hn) (Primrec.nat_mul.comp ri hn)
    (Primrec.snd.comp hl) (Primrec.snd.comp hr))

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSelectorStream
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Streaming a binary kernel's selectors from the address width

The address words are generated on the work tapes, without an explicit input
address per record. The P192 generator writes every word, including leading
zeroes, in lexicographic order. The table lookup parses each complete address
and selects one entry before continuing to the next address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelSelector

open IntegerMultiplication IntegerMultiplication.Code
open Adic
open KernelSelectorAlign

noncomputable def digitBit (i : Fin 2) := decide (i.val = 1)

end KernelSelector

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCartesian
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cartesian products of encoded streams

To build a row, replicate the prefix record using a unary ruler read from the
local table, then zip it with the table. To build the entire stream, use the
same procedure to attach a private copy of the table to every prefix. All
replications, zips and list traversals use the P192 stack commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

theorem sizeReplicate (n : ℕ) (x : X) :
    size (List.replicate n x) = n * (size x + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

omit [Codec X] [Codec Y] in
theorem zipConstantRight (l : List X) (y : Y) :
    l.zip (List.replicate l.length y) = l.map fun x => (x,y) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.replicate_succ, ih]

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleSpectator
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def suffix (b : ℕ) (xs : List X) : List X :=
  xs.flatMap fun x => List.replicate b x

noncomputable def expand (p b : ℕ) (xs : List X) : List X :=
  (List.replicate p (suffix b xs)).flatten

@[simp] theorem map_expand {Y : Type*} (f : X → Y) (p b : ℕ) (xs : List X) :
    (expand p b xs).map f = expand p b (xs.map f) := by
  simp [expand, suffix, List.map_flatten, List.map_flatMap, List.flatMap_map]

@[simp] theorem length_suffix (b : ℕ) (xs : List X) : (suffix b xs).length = xs.length*b := by
  induction xs with
  | nil => simp [suffix]
  | cons a xs ih => simp [suffix, Nat.succ_mul, Nat.add_comm]

@[simp] theorem length_expand (p b : ℕ) (xs : List X) :
    (expand p b xs).length = p*(xs.length*b) := by
  induction p with
  | zero => simp [expand]
  | succ p ih => simp only [expand, List.replicate_succ, List.flatten_cons,
      List.length_append, length_suffix, Nat.succ_mul] at *; omega

end KernelScaleSpectator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing adjacent records into butterfly inputs

An odd-bit butterfly pairs consecutive records on a lexicographic tape.
Both conversions below have linear cost in the encoded array size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PairRows

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*}

/-- The serialization of a row of ordered pairs as consecutive records. -/
noncomputable def consecutive (l : List (X × X)) : List X := l.flatMap (fun p => [p.1, p.2])

@[simp] theorem consecutive_nil : consecutive ([] : List (X × X)) = [] := rfl

@[simp] theorem consecutive_cons (p : X × X) (l : List (X × X)) :
    consecutive (p :: l) = p.1 :: p.2 :: consecutive l := rfl

variable [Codec X]

theorem size_consecutive (l : List (X × X)) : size (consecutive l) = size l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]; omega

noncomputable def pairBody : Cmd :=
  splitRoot 0 (give 0) <|
    (move 0 1 2).join (splitRoot 0 (fun _ => .pass) <|
      (move 1 0 2).join ((pack 0).join <|
        (move 0 1 2).join ((Prog.again 0).join ((move 1 0 2).join (pack 0)))))

/-- Write the two components of each pair to consecutive output positions. -/
theorem unpackPairs : Easy (consecutive (X := X)) := by
  have localPair : Easy (fun p : X × X => [p.1, p.2]) := by fun_prop
  have flatten := localPair.mapping.compose Easy.flatten
  have h : consecutive (X := X) =
      (fun l : List (X × X) => (l.map fun p => [p.1, p.2]).flatten) := by
    funext l
    induction l with
    | nil => rfl
    | cons p l ih => simp [ih]
  rw [h]
  exact flatten

end PairRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNode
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

structure Shape where
  level : ℕ
  pref : ℕ
  suff : ℕ
  w : ℕ
  pref_pos : 0 < pref
  suff_pos : 0 < suff

/-- Number of selected bits of a level-`j` piece. -/
noncomputable def grow (A j : ℕ) := 2 * A^j

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_WalshPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- Dividing a row number by the batch width gives its index on a child stream,
and the remainder selects the stream. The inverse linear address interleaves
the children in the original order. -/
noncomputable def splitRows (groups W : ℕ) : Fin (groups * W) ≃ Fin groups × Fin W :=
  finProdFinEquiv.symm

@[simp] theorem splitRows_group {groups W : ℕ} (r : Fin (groups * W)) :
    ((splitRows groups W r).1 : ℕ) = r.val / W := rfl

@[simp] theorem splitRows_stream {groups W : ℕ} (r : Fin (groups * W)) :
    ((splitRows groups W r).2 : ℕ) = r.val % W := rfl

open Asymptotics in
/-- Fixed polynomial fanout is eventually smaller than the available spectator field. -/
theorem eventually_pow_le_two_pow_half (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, k ^ d ≤ 2 ^ (k / 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (d + 1) (by norm_num : (1 : ℝ) < 2)).def
      zero_lt_one)
  filter_upwards [eventually_ge_atTop (2 * max N (3 ^ d) + 2)] with k hk
  have hj : N ≤ k / 2 := by omega
  have h3 : 3 ^ d ≤ k / 2 := by omega
  have hpoly : (k / 2) ^ (d + 1) ≤ 2 ^ (k / 2) := by
    have hs := hN (k / 2) hj
    simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast, abs_of_pos (by norm_num : (0:ℝ)<2),
      one_mul] at hs
    exact_mod_cast hs
  calc k ^ d ≤ (3 * (k / 2)) ^ d := Nat.pow_le_pow_left (by omega) _
       _ = (k / 2)^d * 3^d := by rw [mul_pow, mul_comm]
       _ ≤ (k / 2)^d * (k / 2) := Nat.mul_le_mul_left _ h3
       _ = (k / 2)^(d+1) := (pow_succ _ _).symm
       _ ≤ 2 ^ (k / 2) := hpoly

end WalshPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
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

theorem below_power (n : ℕ) : n < 2^(Nat.clog 2 (n+1)) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRulers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine changes of a unary width ruler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication IntegerMultiplication.Code

noncomputable def affineTally (a b : ℕ) (l : Tally) : Tally :=
  (l.map fun _ => tally a).flatten ++ tally b

theorem easyAffine (a b : ℕ) : Easy (affineTally a b) := by
  unfold affineTally
  fun_prop

theorem affine_tally (a b k : ℕ) : affineTally a b (tally k) = tally (a*k+b) := by
  simp [affineTally, tally, Nat.mul_comm]

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateBoxCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective space for every pair of Fourier permutation reserve degrees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open DigitPacking Controlled

/-- Once the binary logarithm exceeds five, the exponential covers this
quadratic, hence every fixed multiple of the logarithm below that logarithm. -/
theorem quadratic_dyadic {b : ℕ} (hb : 5 ≤ b) : b*(b+1) ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    have step : (b+1)*(b+1+1) ≤ 2*(b*(b+1)) := by nlinarith
    exact step.trans (by simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left 2 ih)

noncomputable def boxCutoff (lo hi : ℕ) := 2^(2246+4*(lo+hi))

theorem boxCutoff_primrec : Primrec₂ boxCutoff :=
  (KernelComputableAddress.primrec_pow (.const 2) (Primrec.nat_add.comp (.const 2246)
    (Primrec.nat_mul.comp (.const 4) (Primrec.nat_add.comp .fst .snd)))).to₂

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordered physical address changes of both CRT stream passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

variable {n : ℕ}

theorem fold_conjugate {T X Y : Type*} (p : T → Equiv.Perm X) (e : X ≃ Y)
    (l : List T) (x : X) :
    l.foldl (fun y t => ((e.symm.trans (p t)).trans e) y) (e x) =
      e (l.foldl (fun z t => p t z) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih => simpa only [List.foldl_cons,Equiv.trans_apply,Equiv.symm_apply_apply] using ih (p t x)

theorem fold_scatter {T X V : Type*} (p : T → Equiv.Perm X) (l : List T)
    (v : X → V) (x : X) :
    (l.foldl (fun a t => a ∘ (p t).symm) v) (l.foldl (fun y t => p t y) x) = v x := by
  induction l generalizing v x with
  | nil => rfl
  | cons t l ih =>
    simpa only [List.foldl_cons,Function.comp_apply,Equiv.symm_apply_apply] using
      ih (v ∘ (p t).symm) ((p t) x)

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualPhaseClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and visited cells of the released canonical phase pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin PhysicalWalsh
open Filter

/-- Every polynomial setup over a logarithmic address width can be charged
to a single sweep of the full array, uniformly including small widths. -/
theorem setup_le_array {I : Type} {k p : I → ℕ} (H : Dom k p) :
    ∃ C : ℕ, ∀ i, p i ≤ C * 2^(k i) := by
  obtain ⟨d,A,hA⟩ := H
  obtain ⟨L,hL⟩ := eventually_atTop.1 (WalshPadding.eventually_pow_le_two_pow_half d)
  let M := (L+1)^d+1
  refine ⟨A*M, fun i ↦ ?_⟩
  suffices h : (k i+1)^d ≤ M * 2^k i by
    simpa only [Nat.mul_assoc] using (hA i).trans (Nat.mul_le_mul_left A h)
  by_cases h : L ≤ k i + 1
  · refine (hL (k i+1) h).trans ?_
    have ex := Nat.pow_le_pow_right (by decide : 0 < 2) (show (k i+1)/2 ≤ k i by omega)
    exact ex.trans (Nat.le_mul_of_pos_left _ (by dsimp [M]; omega))
  · have p := Nat.pow_le_pow_left (show k i+1 ≤ L+1 by omega) d
    exact p.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right M (Nat.two_pow_pos _)))

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_IntegerBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From the padded-array budget to the input-length exponents

The array work is charged on all `N = 2^k` records and additive setup is
polynomial in `k`. The conversion uses the actual rounded digit counts and
address width. For each strictly larger exponent it absorbs every fixed
power of the extra `1 + log(2+k)` factor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open DigitPacking Filter

/-- Full array charge with polylogarithmic per-record overhead and a separate
polynomial setup allowance. -/
noncomputable def integerBudget (C P ρ : ℝ) (l d n : ℕ) : ℝ :=
  let k := addressBits n
  C * ((capacity n : ℝ) * k) * (1 + (k:ℝ))^ρ * (1 + Real.log (2+k))^l +
    P * (1 + (k:ℝ))^d

/-- The range of exponents below `γ` absorbs all logarithmic factors in the
integer budget and the cost of computing the shape and other short data. -/
theorem eventually_integerBudget_le {C P ρ γ : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hρ : 0 ≤ ρ) (hργ : ρ < γ) (l d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      integerBudget C P ρ l d n ≤ K * n * logScale n ^ γ := by
  let A := 5 + (Real.log 2)⁻¹
  have ha : 0 < A := by dsimp [A] <;> positivity
  have ht : Tendsto (fun n => (2:ℝ) + addressBits n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp addressBits_tendsto_atTop)
  have hslack := ht.eventually (eventually_logSlack 1 zero_le_one l hργ)
  have hset := addressBits_tendsto_atTop.eventually (eventually_polynomial_le_array_length P hP d)
  refine ⟨48 * (C * A^γ + 1), by positivity, ?_⟩
  filter_upwards [hslack, hset, eventually_ge_atTop (2:ℕ),
    addressBits_tendsto_atTop.eventually_ge_atTop 1] with n hover hsetup hn hk
  let k := addressBits n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_nonneg hn'
  have hs : 1 ≤ logScale n := by unfold logScale; linarith
  have hs' : 1 ≤ logScale n ^ γ := Real.one_le_rpow hs (le_trans hρ hργ.le)
  have hx : 2 + (k:ℝ) ≤ A * logScale n := by
    have hu := (addressBits_log_bounds hn).2
    change (k:ℝ) ≤ _ at hu
    rw [div_eq_mul_inv] at hu
    unfold A logScale
    nlinarith [(inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))]
  have hlogk : 0 ≤ 1 + Real.log (2+(k:ℝ)) := by
    have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (2+k:ℝ))
    linarith
  have hex : (1+(k:ℝ))^ρ * (1+Real.log (2+k))^l ≤ A^γ * logScale n ^ γ := by
    calc
      _ ≤ (2+(k:ℝ))^ρ * (1+Real.log (2+k))^l := by gcongr; linarith
      _ ≤ (2+(k:ℝ))^γ := by simpa only [one_mul, mul_comm] using hover
      _ ≤ (A*logScale n)^γ := Real.rpow_le_rpow (by positivity) hx (le_trans hρ hργ.le)
      _ = _ := Real.mul_rpow ha.le (zero_le_one.trans hs)
  have hvol : (capacity n:ℝ) * k ≤ 48*(n:ℝ) := by exact_mod_cast (packed_volume hn).2
  have hcap : P * (1+(k:ℝ))^d ≤ (capacity n:ℝ) := by
    simpa only [capacity, Nat.cast_pow, Nat.cast_ofNat] using hsetup
  have hsetup' : P * (1+(k:ℝ))^d ≤ 48*(n:ℝ)*logScale n^γ := by
    calc
      _ ≤ (capacity n:ℝ) := hcap
      _ ≤ (capacity n:ℝ)*k :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk)
      _ ≤ 48*(n:ℝ) := hvol
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs'
  calc
    integerBudget C P ρ l d n =
      C*((capacity n:ℝ)*k)*((1+(k:ℝ))^ρ * (1+Real.log (2+k))^l) + P*(1+(k:ℝ))^d := by
        unfold integerBudget; ring
    _ ≤ C*(48*(n:ℝ))*(A^γ*logScale n^γ) + 48*(n:ℝ)*logScale n^γ := by gcongr
    _ = _ := by ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRouterClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paying for Walsh address routing at a recursive node

The rectangular swap and the guarded XOR share a word-volume factor. The
logarithmic factor from their elementary scans depends on the compact
descriptor, whose size is linear in the precision on an occupied node.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.RouterClock

open PhysicalWalsh

noncomputable def logWidth (n : ℕ) : ℝ := 1 + Real.log (2+n)

theorem one_le_logWidth (n : ℕ) : 1 ≤ logWidth n := by
  have h := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ 2+(n:ℝ))
  unfold logWidth
  linarith

theorem clog_logWidth (n : ℕ) :
    (Nat.clog 2 (n+1):ℝ) ≤ (1+(Real.log 2)⁻¹)*logWidth n := by
  have hs : logScale (n+1) ≤ logWidth n := by
    unfold logWidth logScale
    push_cast
    have h := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ 2+n by linarith)
    linarith
  have hmax : (Nat.clog 2 (n+1):ℝ) ≤ (max 1 (Nat.clog 2 (n+1)) : ℕ) :=
    Nat.cast_le.mpr (le_max_right ..)
  exact (hmax.trans (clog_le_logScale (Nat.succ_pos n))).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

end PhysicalWalshNode.RouterClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorReserve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space and payload reserves for a binary XOR window

High spectators index rows, and low spectators are packed into each cell of
the row program. The raw record width can be any positive natural. Both row
headers and dimension rulers are charged to the original bit volume.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorReserve

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Packed IntegerMultiplication.Strip NearSquareRoot.Controlled
open NearSquareRoot.Space Filter

noncomputable def pack (B m : ℕ) := 2^B*m
noncomputable def rowWidth (N B m : ℕ) := 2^N*pack B m
noncomputable def volume (R N B m : ℕ) := 2^(R+N+B)*m

theorem rows_volume (R N B m : ℕ) : 2^R*rowWidth N B m = volume R N B m := by
  simp only [volume,rowWidth,pack,pow_add,mul_assoc]

end PhysicalWalsh.XorReserve

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The whole CRT sweep on the multiplication record array

At every tree depth the program emits two switch directions for each bit of
the common width. Every switch stage partitions its targets into guarded
batches. Each batch pays for two position permutations and one masked row
pass. The two fixed-point components use two equal-width signed bit strings.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTBudget

open Filter DigitPacking Controlled PositionProgram

/-- Each packed bit row consists of both signed fixed-point component words. -/
noncomputable def volume (n : ℕ) := capacity n * (2 * (FixedPoint.componentBits (addressBits n) + 1))

theorem volume_le (n : ℕ) (hk : 1 ≤ addressBits n) :
    volume n ≤ 202*(capacity n * addressBits n) := by
  have h : 2*(FixedPoint.componentBits (addressBits n)+1) ≤ 202*addressBits n := by
    unfold FixedPoint.componentBits; omega
  exact (Nat.mul_le_mul_left (capacity n) h).trans (le_of_eq (by ac_rfl))

/-- The full swept bit arena, including padding, is linear in input length. -/
theorem volume_le_linear {n : ℕ} (hn : 2 ≤ n) : volume n ≤ 9696*n := by
  have hk : 1 ≤ addressBits n := by
    have := width_pos hn; have := width_le_twice_addressBits hn; omega
  calc
    _ ≤ 202*(capacity n * addressBits n) := volume_le n hk
    _ ≤ 202*(48*n) := Nat.mul_le_mul_left _ (packed_volume hn).2
    _ = _ := by ring

theorem input_le_volume {n : ℕ} (hn : 2 ≤ n) : n ≤ volume n := by
  apply (packed_volume hn).1.trans
  change capacity n * addressBits n ≤ capacity n * (2 * (FixedPoint.componentBits (addressBits n) + 1))
  exact Nat.mul_le_mul_left _ (by unfold FixedPoint.componentBits; omega)

theorem setup_fits (deg : ℕ) : ∀ᶠ n : ℕ in atTop, (addressBits n+1)^deg ≤ volume n := by
  filter_upwards [addressBits_tendsto_atTop.eventually
    (eventually_polynomial_le_array_length 1 zero_le_one deg)] with n hn
  have h : (addressBits n+1)^deg ≤ capacity n := by
    change 1*(1+(addressBits n:ℝ))^deg ≤ (2:ℝ)^addressBits n at hn
    rw [one_mul,add_comm] at hn
    exact_mod_cast hn
  exact h.trans <| Nat.le_mul_of_pos_right _ (by unfold FixedPoint.componentBits; positivity)

noncomputable def L (k : ℕ) := 1 + Nat.clog 2 (k+1)

theorem length_le_sum (xs : List ℕ) (h : ∀ x ∈ xs, 0 < x) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons,List.sum_cons]; omega

end FixedCandidate.CRTBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBudgetNative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Admission of concrete CRT target batches to the native sparse mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTBudget

open IntegerMultiplication Controlled CRTTable CRTTable.Native

/-- Flattening the external fields of the emitted plan uses exactly their
total width in the original CRT tree. This counts every port on a control
axis, including those of the shorter final field. -/
theorem externalSlots_length (box : List (ℕ × ℕ)) (n : ℕ) :
    (externalSlots (axisWidth box) n).length = ((CRTTree.controls n box).map Prod.fst).sum := by
  have recover : (List.finRange box.length).map box.get = box := by
    apply List.ext_getElem <;> simp
  have eq := CRTTree.controls_map box.get n (List.finRange box.length)
  rw [recover] at eq
  have count (xs : List (Fin box.length)) :
      (xs.sigma fun i => List.finRange (axisWidth box i)).length = (xs.map (axisWidth box)).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [List.sigma] at *
  rw [externalSlots,count,List.map_reverse,List.sum_reverse,eq,List.map_map]
  rfl

end FixedCandidate.CRTBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchPriceTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the seed and both reflection tables to a batch's storage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication.Code NearSquareRoot.Controlled

/-- A polynomial computation on the address width fits in a constant multiple
of the outer arena whenever the arena can hold all occupied record rows. -/
theorem polynomial_setup_le_width {X : Type} {k c width s : X → ℕ}
    (cost : Dom k s) (occupied : ∀ x, 0 < c x)
    (volume : ∃ C : ℕ, ∀ x, 2 ^ k x * c x ≤ C * (width x + 1)) :
    ∃ A : ℕ, ∀ x, s x ≤ A * (width x + 1) := by
  obtain ⟨L, setup⟩ := FixedPoint.setup_le_array cost
  obtain ⟨C, rows⟩ := volume
  refine ⟨L * C, fun x => ?_⟩
  have cells := (Nat.le_mul_of_pos_right (2 ^ k x) (occupied x)).trans (rows x)
  exact (setup x).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left L cells)

end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selecting active CRT targets by physical batch and switch depth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Carry

/-- Typed enumeration of exactly the indices executed by the designated batch. -/
noncomputable def activeBlocks {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).filter fun i => decide (i.val / k = β) && decide (step < w i)

theorem mem_activeBlocks {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) (i : Fin d) :
    i ∈ activeBlocks k β step w ↔ i.val / k = β ∧ step < w i := by
  simp [activeBlocks]

theorem activeBlocks_nodup {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    (activeBlocks k β step w).Nodup := (List.nodup_finRange d).filter _

theorem collect {X Y : Type} (l : List X) (f : X → Y) (p : X → Bool) :
    ((l.map fun x => (f x,p x)).filter Prod.snd).map Prod.fst = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h,ih]

/-- Enumerate the selected blocks by `Fin b`, as required by the batch header and the target layout. -/
noncomputable def selectBlock {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    Fin (activeBlocks k β step w).length ↪ Fin d :=
  ⟨(activeBlocks k β step w).get, List.nodup_iff_injective_getElem.mp (activeBlocks_nodup ..)⟩


end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDirectory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete physical batch directory generated from each CRT stage seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Carry Controlled CRTTable

variable {k l : ℕ}
  {box : List (ℕ × ℕ)}
  {d : ℕ}

noncomputable abbrev targetWidth (box : List (ℕ × ℕ)) (depth : ℕ) (b : Fin (targetOrder box.length depth).length) :=
  axisWidth box (targetAxis box.length depth (targetRank box.length depth b))

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical directory sweeps acting on one permuted array

The directory is consumed in its original order. Each switch acts on the array in
place in the sense of the bounded register interface. The space estimate charges one
live array, the remaining directory and the largest single-stage workspace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PermutationSweep
open IntegerMultiplication IntegerMultiplication.Code
open Space Benes

variable {S D V : Type*}

/-- The address of an element after the first `j` records of the directory. -/
noncomputable def before (xs : List S) (stage : S → Equiv.Perm D) (j : ℕ) : Equiv.Perm D :=
  (xs.take j).foldl (fun p s => p.trans (stage s)) (Equiv.refl D)

theorem before_succ (xs : List S) (stage : S → Equiv.Perm D) (j : ℕ) (hj : j < xs.length) :
    before xs stage (j+1) = (before xs stage j).trans (stage xs[j]) := by
  unfold before
  rw [List.take_succ_eq_append_getElem hj,List.foldl_append]
  rfl

end PermutationSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTNative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running complete CRT passes from native record-permutation kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking Space

variable {I : Type} (n : I → ℕ) (inv : Bool)

/-- Any polynomial setup allowance for these small headers fits linearly in the original operand. -/
theorem setupCap {J : Type} {n : J → ℕ} (hn : ∀ i, 2 ≤ n i)
    (t : J → ℕ) (d : Dom (fun i => addressBits (n i)) t) : ∃ C : ℕ, ∀ i, t i ≤ C*(n i+1) := by
  obtain ⟨B,hB⟩ := setup_le_array d
  refine ⟨B*192,fun i => (hB i).trans ?_⟩
  have vol := array_volume (hn i)
  have cap : 2^(addressBits (n i)) ≤ 192*(n i+1) :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans
      (vol.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cap

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatchCases
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coverage, size and effective native-seed bounds for active CRT batches -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Controlled CRTTable

theorem range_iff {d : ℕ} (cap β j : ℕ) (w : Fin d → ℕ) (z : Fin d) :
    (∃ i, selectBlock cap β j w i = z) ↔ z.val/cap = β ∧ j < w z := by
  rw [← mem_activeBlocks]
  exact List.mem_iff_get.symm

theorem selected_count {d cap : ℕ} (pos : 0 < cap) (β j : ℕ) (w : Fin d → ℕ) :
    (activeBlocks cap β j w).length ≤ cap := by
  let sel := selectBlock cap β j w
  let slot (q : Fin (activeBlocks cap β j w).length) : Fin cap := ⟨(sel q).val % cap,Nat.mod_lt _ pos⟩
  have same (q : Fin (activeBlocks cap β j w).length) : (sel q).val / cap = β :=
    ((range_iff _ _ _ _ _).mp ⟨q,rfl⟩).1
  have inj : Function.Injective slot := by
    intro q s eq
    apply sel.injective
    apply Fin.ext
    have m : (sel q).val % cap = (sel s).val % cap := congrArg Fin.val eq
    calc
      _ = cap*((sel q).val/cap)+(sel q).val%cap := (Nat.div_add_mod ..).symm
      _ = cap*((sel s).val/cap)+(sel s).val%cap := by rw [same q,same s,m]
      _ = _ := Nat.div_add_mod ..
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective slot inj

noncomputable def which (d depth cap : ℕ) (r : TargetIndex d depth) :=
  ((targetRank d depth).symm r).val/cap

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the complete ordered CRT sweep from a varying physical stage program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking

variable {P : Type} [Primcodable P] {I : P → Type}

noncomputable section

theorem spent (C a b : ℕ) : a + C*(b+1)+1 ≤ (C+2)*(a+b+1) := by
  have h := Nat.mul_le_mul_left C (show b+1 ≤ a+b+1 by omega)
  rw [Nat.add_mul]
  omega

theorem peak (C a b : ℕ) : C*(b+1)+a+1 ≤ (C+2)*(a+b+1) := by
  have h := Nat.mul_le_mul_left C (show b+1 ≤ a+b+1 by omega)
  rw [Nat.add_mul]
  omega

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidthRestore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restoring a compact header across an affine pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code Space GeneratorSyntax

structure Usage where
  time : ℕ
  space : ℕ
  depth : ℕ

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveHalfStage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective CRT half-stage and full native sweep

The uniform emitter uses the batch command of its candidate for every entry of the
generated directory. Building that directory and traversing the packed array cost
linear overhead per half-stage. Each batch reuses the same scratch space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Half
open IntegerMultiplication Code DigitPacking FixedPoint
open NearSquareRoot.CRTTable

noncomputable section

variable {P : Type} [Primcodable P] {I : P → Type}

theorem enlarge (c a b : ℕ) :
    a + c * (b+1) + 1 ≤ (c+2) * (a+b+1) := by
  have h := Nat.mul_le_mul_left c (show b+1 ≤ a+b+1 by omega)
  rw [Nat.add_mul]
  omega

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedWalshLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh action on the low address bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Matrix

/-- The low `s` bits in a physical address of width `k`, indexed from zero. -/
noncomputable def lowBits (k s : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun p => p.val < s)

@[simp] theorem mem_lowBits {k s : ℕ} (p : Fin k) : p ∈ lowBits k s ↔ p.val < s := by
  simp [lowBits]

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source parameters for a compiled row of dyadic coefficients

The row ruler and the magnitudes of its integer weights are primitive
recursive functions of the literal opcode and the row and column numbers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication KernelPass KernelPass.ComputableSyntax
open KernelComputableDyadic

set_option maxHeartbeats 900000

noncomputable abbrev Row := Op × ℕ
noncomputable abbrev Entry := Row × ℕ

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectCore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linking a generated tag table to its physical scalar actions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code GeneratorSyntax KernelPass Filter
open KernelPass.ComputableSyntax
open KernelScaleSpectator (expand)

noncomputable abbrev Params := ℕ × Op
noncomputable abbrev Tags := ℕ × ℕ × List ℕ

end EffectiveScale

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

/-- The exponent index, two position-router reserve degrees, and sparse mask
reserve degree. No component encodes a certificate of a good resource bound. -/
noncomputable abbrev Guess := ℕ × ℕ × ℕ × ℕ
noncomputable def exponent (p : Guess) := p.1
noncomputable def positionLow (p : Guess) := p.2.1
noncomputable def positionHigh (p : Guess) := p.2.2.1
noncomputable def exterior (p : Guess) := p.2.2.2

noncomputable def positionCutoff (p : Guess) := boxCutoff (positionLow p) (positionHigh p)

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowEnds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named row preparation and collection for a variable packed XOR window -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Packed Controlled Controlled.PositionProgram Space XorReserve

theorem price {a n u b : ℕ} (hn : 0 < n) (hb : 0 < b) (hu : u ≤ b) :
    a*(n*(2*u+2)+2)+1 ≤ 6*(a*n*b)+1 := by
  have first : n*(2*u+2) ≤ 4*(n*b) := by
    rw [Nat.mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have pos : 1 ≤ n*b := Nat.mul_pos hn hb
  have step := Nat.mul_le_mul_left a (show n*(2*u+2)+2 ≤ 6*(n*b) by omega)
  rw [show a*(6*(n*b)) = 6*(a*n*b) by ring] at step
  omega

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite phase control around a shared stack compiler

Each phase runs one command on the same data registers. On return to the
empty control stack, one transition can select a phase and consume a test bit.
The phase label costs no simulated steps inside a command, and the stacks at
every prefix coincide with those of the underlying compiled command.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkDispatch

open IntegerMultiplication IntegerMultiplication.Code

variable {F : Type} [Fintype F] (cmd : F → Cmd)

noncomputable def area : List (Prog.Loc Ltr) :=
  Finset.univ.toList.flatMap (fun f => Prog.sites [] (cmd f))

noncomputable instance instFinitePtrLtrArea : Finite (Prog.Ptr (area cmd)) := by
  classical
  exact (Fintype.subtype (area cmd).toFinset (by simp)).finite

noncomputable instance instFiniteIdxLtrArea : Finite (Prog.Idx (area cmd)) := by
  classical
  exact (Fintype.subtype (Prog.used (area cmd)).toFinset (by simp)).finite

theorem good (f : F) : Prog.Good (area cmd) [] (cmd f) := by
  intro l hl
  exact List.mem_flatMap.mpr ⟨f, by simp, hl⟩

noncomputable def entry (f : F) : Prog.Pc (area cmd) := some ⟨([], cmd f), good cmd f (Prog.sites_self _ _)⟩

noncomputable def output : Prog.Ix (area cmd) := some ⟨0, by simp [Prog.used]⟩

noncomputable abbrev Control := F × Prog.Pc (area cmd)
noncomputable abbrev Base := SM.Config (Prog.Sym (area cmd)) (Prog.Pc (area cmd)) (Prog.Ix (area cmd))
noncomputable abbrev Config := SM.Config (Prog.Sym (area cmd)) (Control cmd) (Prog.Ix (area cmd))

/-- A successful branch gives its destination and whether it consumes the top
letter of register zero. A missing branch halts the whole machine. -/
noncomputable abbrev Route := F → (Prog.Ix (area cmd) → Option (Prog.Sym (area cmd))) → Option (F × Bool)

noncomputable def wrap (f : F) (x : Base cmd) : Config cmd := ⟨(f, x.pc), x.stack⟩

noncomputable def rule (route : Route cmd) :
    SM.Rule (Prog.Sym (area cmd)) (Control cmd) (Prog.Ix (area cmd)) := by
  classical
  exact fun (f, q) stk =>
    match Prog.compile (area cmd) q stk with
    | some (q', acts) => some ((f, q'), acts)
    | none =>
      match q, stk none with
      | none, none => (route f stk).map fun (g, pop) =>
          ((g, entry cmd g), if pop then Function.update (fun _ => .skip) (output cmd) .pop
                               else fun _ => .skip)
      | _, _ => none

noncomputable def start (f : F) : Control cmd := (f, entry cmd f)

noncomputable def beginPhase (f : F) (r : Reg Ltr) : Config cmd :=
  wrap cmd f (Prog.machine (area cmd) (entry cmd f) r [])

noncomputable def endPhase (f : F) (r : Reg Ltr) : Config cmd :=
  wrap cmd f (Prog.machine (area cmd) none r [])

variable (route : Route cmd)

@[simp] theorem tops_output (f : F) (r : Reg Ltr) :
    SM.tops (endPhase cmd f r) (output cmd) = (r 0).head?.map Sum.inl := by
  simp [SM.tops, endPhase, wrap, Prog.machine, output]

open Schoolbook (raw)

end ChunkDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical control flow of a bounded chunk attempt

The row test leaves a Boolean above the current record. The driver consumes
this letter and leaves the record in place. The digit command and the fixed
controller commands always return to an empty return stack.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkControl

open IntegerMultiplication IntegerMultiplication.Code Schoolbook
open ChunkDispatch

inductive Phase | load | test | prepare | digit | collect | emit
  deriving DecidableEq

noncomputable instance instFintypePhase : Fintype Phase where
  elems := {.load, .test, .prepare, .digit, .collect, .emit}
  complete i := by cases i <;> decide

structure Driver where
  load : Cmd
  test : Cmd
  prepare : Cmd
  collect : Cmd
  emit : Cmd

variable (cmd : Phase → Cmd)

noncomputable def route : Route cmd
  | .load, _ => some (.test, false)
  | .test, seen => match seen (ChunkDispatch.output cmd) with
    | some (.inl (.bit b)) => some (if b then .emit else .prepare, true)
    | _ => none
  | .prepare, _ => some (.digit, false)
  | .digit, _ => some (.collect, false)
  | .collect, _ => some (.test, false)
  | .emit, _ => none

noncomputable abbrev machine := rule cmd (route cmd)

variable {cmd}

noncomputable abbrev Height (s : Reg Ltr) (H : ℕ) := ∀ i, (s i).length ≤ H

end ChunkControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkCursors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform row and column cursors for fenced products -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkCursor

open IntegerMultiplication.Code

/-- Each axis stores its remaining digit count and its current bit offset.
The descriptor also stores the width of a digit and the number of digits. -/
noncomputable abbrev Cursor := (Tally × Tally) × (Tally × Tally) × Tally × Tally

noncomputable def atPair (r u i j : ℕ) : Cursor :=
  ((tally (r-i), tally (i*u)), (tally (r-j), tally (j*u)), tally u, tally r)

noncomputable def initial (p : Tally × Tally) : Cursor :=
  ((p.2, []), (p.2, []), p.1, p.2)

noncomputable def columnStep (c : Cursor) : Cursor :=
  (c.1, (c.2.1.1.tail,c.2.1.2 ++ c.2.2.1), c.2.2)

noncomputable def rowStep (c : Cursor) : Cursor :=
  ((c.1.1.tail,c.1.2 ++ c.2.2.1), (c.2.2.2,[]), c.2.2)

/-- The two end tests are ordinary inspections of runtime unary data. -/
noncomputable def advance (c : Cursor) : Cursor :=
  bif c.2.1.1.tail.isEmpty then rowStep c else columnStep c

noncomputable def exhausted (c : Cursor) := c.1.1.isEmpty

end ChunkCursor

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplicationInputs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite input families and the scheduler's absolute linear space radius -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

/-- Equal-length binary inputs include every leading-zero pattern. -/
noncomputable abbrev Input (n : ℕ) := {_p : (Fin n → Bool) × (Fin n → Bool) // 0 < n}

noncomputable def xbits {n : ℕ} (u : Input n) : List Bool := List.ofFn u.val.1
noncomputable def ybits {n : ℕ} (u : Input n) : List Bool := List.ofFn u.val.2

@[simp] theorem xbits_length {n : ℕ} (u : Input n) : (xbits u).length = n := by simp [xbits]
@[simp] theorem ybits_length {n : ℕ} (u : Input n) : (ybits u).length = n := by simp [ybits]

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkFallback
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Index-zero schoolbook trial

The fallback arm takes one actual multitape transition per tick and returns
its halted configuration on the next tick. The other arm runs the supplied
positive trials unchanged. Both are evaluated by the same bounded scheduler.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkFallback

open IntegerMultiplication
open ScheduleMachine (Input xbits ybits)

structure Physical where
  A : Type
  Q : Type
  I : Type
  finiteA : Finite A
  finiteQ : Finite Q
  finiteI : Finite I
  bit : Bool → A
  sep : A
  blank : A
  inp : I
  out : I
  beginState : Q
  machine : TM.Rule A Q I
  time : ℕ
  space : ℕ
  bits : Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧ inp ≠ out
  runs : ∀ n (u : Input n), ∃ t finish z,
    Trace (TM.advance machine) (initialConfig beginState inp bit sep blank (xbits u) (ybits u)) t finish ∧
    TM.advance machine finish = none ∧ TM.whole blank (z.map bit) (finish.tape out) ∧
    z.length = 2*n ∧ bitValue z = bitValue (xbits u) * bitValue (ybits u) ∧ t ≤ time*n^2 ∧
    VisitsAtMost machine (initialConfig beginState inp bit sep blank (xbits u) (ybits u)) t (space*n)

end ChunkFallback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkGuard
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical fences for digit calls

A stack-machine segment of height at most `H` is released to fixed tapes.
The same local guard is used at every radius: the endpoints are represented
on two tracks. Its space bound at an arbitrary cutoff applies even if the
candidate fails to return or attempts to cross an endpoint.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkGuard

open IntegerMultiplication IntegerMultiplication.TM
open Uniform.Fence

variable {A Q I : Type} [DecidableEq I] [Fintype I]

noncomputable def left {J : Type} (R : ℕ) (_ : J) : ℤ := -(R : ℤ)
noncomputable def right {J : Type} (R : ℕ) (_ : J) : ℤ := R

/-- Reading the data track restores the original alphabet and the head coordinate. -/
noncomputable def data {X : Type} (T : Tape (Symbol X)) : Tape X := ⟨T.pos, fun z => (T.view z).1⟩

@[simp] theorem data_markedTape {X : Type} (lo hi : ℤ) (T : Tape X) :
    data (markedTape lo hi T) = T := rfl

end ChunkGuard

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkGuardInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a common radius while preserving the candidate input

The fence sweeps inspect only the external width tape. Every work tape keeps
its own data symbols, including a candidate operand stream already loaded at
the origin. On return the work tapes have exactly the representation expected
by the guarded transition rule.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkGuard

open IntegerMultiplication IntegerMultiplication.TM
open NearSquareRoot.Uniform

variable {A J : Type}

noncomputable def keepData (a : ℤ → A) (T : Tape (Fence.Symbol A)) : Tape (Fence.Symbol A) :=
  ⟨T.pos, fun j => (a (T.pos+j), (T.view j).2)⟩

noncomputable def preserve (w : J → ℤ → A) (c : Config (Fence.Symbol A) FenceInit.Control (Option J)) :
    Config (Fence.Symbol A) FenceInit.Control (Option J) :=
  ⟨c.pc, fun j => match j with
    | none => c.tape none
    | some i => keepData (w i) (c.tape (some i))⟩

variable [DecidableEq A] (sep blank : A)

/-- `none` is the read-only width tape. The other tapes are independently
loaded streams, with every marker initially clear. -/
noncomputable def beforeInit (s : List A) (words : J → List A) : Config (Fence.Symbol A) FenceInit.Control (Option J) :=
  ⟨.scan true, fun j => Tape.loaded (FenceInit.plain blank)
    (((match j with | none => s | some i => words i)).map FenceInit.plain)⟩

noncomputable def afterInit (s : List A) (words : J → List A) (R : ℕ) : Config (Fence.Symbol A) FenceInit.Control (Option J) :=
  ⟨.done, fun j => match j with
    | none => Tape.loaded (FenceInit.plain blank) (s.map FenceInit.plain)
    | some i => Fence.markedTape (-(R : ℤ)) R (Tape.loaded blank (words i))⟩

end ChunkGuard

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleFence
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit products inside a common space fence

The uniform multiplier splits each operand into a power-of-two number of
chunks before running a candidate on a pair of chunks. Padding is independent
of the values of the operands, so these estimates also apply to inputs with
leading zeros.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

/-- The common width of the `r` chunks of an `n`-bit operand. -/
noncomputable def chunkWidth (n r : ℕ) : ℕ := n ⌈/⌉ r

/-- Extract chunk number `i` counting from the least significant end. The
digits absent on the left of a short operand are exactly zero. -/
noncomputable def chunkDigit (b x i : ℕ) : ℕ := x / b ^ i % b

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkPhases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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
open Schoolbook (raw)

noncomputable abbrev Runs (c : Cmd) (cost : ℕ) (x y : Reg Ltr) := ∃ t ≤ cost, Prog.Run [] c x t y

end ChunkPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkWholeOutput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A clean output tape for the initialized chunk machine

An additional head follows the tentative output head and receives its data
writes with the fence marks cleared. Both heads start at the origin on blank
tapes. This is one extra simultaneous tape operation per physical transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkWhole.Mirror

open IntegerMultiplication IntegerMultiplication.TM

variable {A Q I : Type}

noncomputable def tape (f : A → A) (T : Tape A) : Tape A := ⟨T.pos, fun i => f (T.view i)⟩

noncomputable def pack (f : A → A) (out : I) (x : Config A Q I) : Config A Q (Option I) :=
  ⟨x.pc, fun j => match j with | none => tape f (x.tape out) | some i => x.tape i⟩

noncomputable def rule (f : A → A) (out : I) (m : Rule A Q I) : Rule A Q (Option I) :=
  fun q reads => (m q (fun i => reads (some i))).map fun (v, ops) =>
    (v, fun j => match j with | none => (f (ops out).1, (ops out).2) | some i => ops i)

end ChunkWhole.Mirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlphabetDigits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic for numbering finite function tables

The first argument in the domain enumeration supplies the least significant digit.
Decoding takes the domain size as a parameter so that trailing zero digits are retained.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.CNumbering

/-- Read a little-endian list of numerical output labels. -/
noncomputable def encodeBase (b : ℕ) (digits : List ℕ) : ℕ := Nat.ofDigits b digits

/-- Read the output label at argument number `k`. -/
noncomputable abbrev digit (b code k : ℕ) : ℕ := KernelComputableAddress.digit b code k

/-- Recover the complete list of output labels for a fixed domain size. -/
noncomputable def decodeBase (b code n : ℕ) : List ℕ := (List.range n).map (digit b code)

theorem primrec_encodeBase : Primrec₂ encodeBase := by
  let step (p : ℕ × List ℕ) (s : ℕ × ℕ) := s.1 + p.1 * s.2
  have hs : Primrec₂ step := (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const 0) hs).to₂.of_eq fun b l =>
    (Nat.ofDigits_eq_foldr b l).symm

variable {X : Type*} [Primcodable X]

theorem primrec_digit {b c k : X → ℕ} (hb : Primrec b) (hc : Primrec c) (hk : Primrec k) :
    Primrec (fun x => digit (b x) (c x) (k x)) :=
  KernelComputableAddress.primrec_digit hb hc hk

theorem primrec_decodeBase {b c n : X → ℕ} (hb : Primrec b) (hc : Primrec c) (hn : Primrec n) :
    Primrec (fun x => decodeBase (b x) (c x) (n x)) :=
  Primrec.list_map (Primrec.list_range.comp hn)
    (primrec_digit (hb.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd).to₂

theorem encodeBase_ofFn {b n : ℕ} (v : Fin n → Fin b) :
    encodeBase b (List.ofFn fun i => (v i).val) = (finFunctionFinEquiv v).val := by
  rw [finFunctionFinEquiv_apply]
  induction n with
  | zero => simp [encodeBase]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    simp only [encodeBase, Nat.ofDigits, Nat.cast_id, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [show Nat.ofDigits b (List.ofFn fun i : Fin n => (v i.succ).val) = _ from ih (v ∘ Fin.succ)]
    simp [pow_succ', Finset.mul_sum, Nat.mul_left_comm]

variable {G H : Type} (g : CNumbering G) (h : CNumbering H)

theorem encodeBase_arrow (f : G → H) :
    encodeBase h.size (g.all.map fun x => (h.equiv (f x)).val) = ((g.arrow h).equiv f).val := by
  change _ = (finFunctionFinEquiv (fun i : Fin g.size => h.equiv (f (g.equiv.symm i)))).val
  rw [← encodeBase_ofFn, all, List.map_map, List.ofFn_eq_map]
  rfl

theorem digit_arrow_symm (c : Fin (g.arrow h).size) (x : G) :
    digit h.size c.val (g.equiv x).val = (h.equiv ((g.arrow h).equiv.symm c x)).val := by
  change _ = (h.equiv (h.equiv.symm (finFunctionFinEquiv.symm c (g.equiv x)))).val
  rw [Equiv.apply_symm_apply]
  rfl

theorem decodeBase_arrow_symm (c : Fin (g.arrow h).size) :
    decodeBase h.size c.val g.size = g.all.map fun x => (h.equiv ((g.arrow h).equiv.symm c x)).val := by
  apply List.ext_getElem
  · simp [decodeBase, all]
  · intro j hj hk
    have hlt : j < g.size := by simpa [decodeBase] using hj
    simpa [decodeBase, all] using digit_arrow_symm g h c (g.equiv.symm ⟨j,hlt⟩)

end CommonAlphabet.CNumbering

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

namespace CommonAlphabet.CNumbering
open _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.CNumbering (phases)
noncomputable abbrev splitPhase := @phases
end CommonAlphabet.CNumbering

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStackRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite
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

noncomputable def action (a : CNumbering A) : CNumbering (SM.Action A) :=
  CNumbering.ofEquiv
    { toFun := fun | .skip => none | .pop => some none | .push x => some (some x)
      invFun := fun | none => .skip | some none => .pop | some (some x) => .push x
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro (_ | (_ | _)) <;> rfl } a.option.option

/-- Runnable source state, or an intermediate holding its destination and the
tuple of pending stack commands. -/
noncomputable def pc (a : CNumbering A) (q : CNumbering Q) (i : CNumbering I) : CNumbering (SM.PC A Q I) :=
  q.sum (q.prod (i.arrow (action a)))

@[simp] theorem option_none (a : CNumbering A) : (a.option.equiv none).val = 0 := by
  change ((finSuccEquiv a.size).symm none).val = 0
  simp

@[simp] theorem option_some (a : CNumbering A) (x : A) :
    (a.option.equiv (some x)).val = (a.equiv x).val+1 := by
  change ((finSuccEquiv a.size).symm (some (a.equiv x))).val = _
  simp

@[simp] theorem action_skip (a : CNumbering A) : ((action a).equiv .skip).val = 0 := by
  change (a.option.option.equiv none).val = _
  simp

@[simp] theorem action_pop (a : CNumbering A) : ((action a).equiv .pop).val = 1 := by
  change (a.option.option.equiv (some none)).val = _
  simp

@[simp] theorem action_push (a : CNumbering A) (x : A) : ((action a).equiv (.push x)).val = (a.equiv x).val+2 := by
  change (a.option.option.equiv (some (some x))).val = _
  simp

@[simp] theorem pc_size (a : CNumbering A) (q : CNumbering Q) (i : CNumbering I) :
    (pc a q i).size = q.size + q.size * (a.size+2)^i.size := rfl

end Generator.StackRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective four-letter machine installation from arbitrary numbered source machines -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.PublicProgram
open CommonAlphabet IntegerMultiplication TM

/-- Decode the two designated literal output symbols by their finite addresses. -/
noncomputable def decode {A : Type} (a : CNumbering A) (bit : Bool → A) (s : A) : Option Bool :=
  if a.equiv s = a.equiv (bit false) then some false
  else if a.equiv s = a.equiv (bit true) then some true else none

end Generator.PublicProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size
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

open CommonAlphabet

variable {T N : Type} [DecidableEq N]

noncomputable def size (codes : List N) : ℕ := codes.dedup.length

noncomputable def rank (codes : List N) (n : N) : ℕ := codes.dedup.idxOf n

/-- Recover the original compiler location at the first occurrence of its code. -/
noncomputable def memberEquiv (encode : T ↪ N) (l : List T) :
    {x // x ∈ l} ≃ {n // n ∈ (l.map encode).dedup} where
  toFun x := ⟨encode x.val, List.mem_dedup.mpr (List.mem_map.mpr ⟨_, x.property, rfl⟩)⟩
  invFun n := by
    let i := (l.map encode).idxOf n.val
    have hi : i < (l.map encode).length := List.idxOf_lt_length_of_mem (List.mem_dedup.mp n.property)
    have hi' : i < l.length := by simpa only [List.length_map] using hi
    exact ⟨l[i], List.getElem_mem hi'⟩
  left_inv x := by
    apply Subtype.ext
    apply encode.injective
    rw [List.getElem_map_rev encode, List.getElem_idxOf]
  right_inv n := by
    apply Subtype.ext
    dsimp only
    rw [List.getElem_map_rev encode, List.getElem_idxOf]

noncomputable def numbering (encode : T ↪ N) (l : List T) : CNumbering {x // x ∈ l} :=
  let codes := l.map encode
  ⟨size codes, (memberEquiv encode l).trans ((List.nodup_dedup codes).getEquiv _).symm⟩

@[simp] theorem numbering_size (encode : T ↪ N) (l : List T) :
    (numbering encode l).size = size (l.map encode) := rfl

@[simp] theorem numbering_rank (encode : T ↪ N) (l : List T) (x : {x // x ∈ l}) :
    ((numbering encode l).equiv x).val = rank (l.map encode) (encode x.val) := rfl

end Generator.SyntaxAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxNumbering
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size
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

noncomputable def ptrNumbering (U : List (Prog.Loc A)) : CNumbering (Prog.Ptr U) :=
  numbering ⟨site letter, site_injective letter⟩ U

noncomputable def idxNumbering (U : List (Prog.Loc A)) : CNumbering (Prog.Idx U) :=
  numbering (Function.Embedding.refl ℕ) (Prog.used U)

@[simp] theorem ptr_size (U : List (Prog.Loc A)) :
    (ptrNumbering letter U).size = size (U.map (site letter)) := rfl

@[simp] theorem ptr_rank (U : List (Prog.Loc A)) (p : Prog.Ptr U) :
    ((ptrNumbering letter U).equiv p).val = rank (U.map (site letter)) (site letter p.val) := rfl

omit [Fintype A] in
@[simp] theorem idx_size (U : List (Prog.Loc A)) :
    (idxNumbering U).size = size (Prog.used U) := by
  change size ((Prog.used U).map id) = _
  simp

omit [Fintype A] in
@[simp] theorem idx_rank (U : List (Prog.Loc A)) (p : Prog.Idx U) :
    ((idxNumbering U).equiv p).val = rank (Prog.used U) p.val := by
  change rank ((Prog.used U).map id) p.val = _
  simp

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a packed compiler row into its named-stack input -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress

variable {A : Type} [Fintype A]

noncomputable def letter (a : CNumbering A) : A ↪ ℕ :=
  ⟨fun v => (a.equiv v).val, (Fin.val_injective).comp a.equiv.injective⟩

noncomputable def symbols (a : CNumbering A) (U : List (Prog.Loc A)) : CNumbering (Prog.Sym U) :=
  a.sum (ptrNumbering (letter a) U)

noncomputable def «stacks» (U : List (Prog.Loc A)) : CNumbering (Prog.Ix U) :=
  (idxNumbering U).option

noncomputable def pcs (a : CNumbering A) (U : List (Prog.Loc A)) : CNumbering (Prog.Pc U) :=
  (ptrNumbering (letter a) U).option

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition tables for computably varying P192 programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet Generator.StackRows

variable {X : Type} [Primcodable X]

variable {A : Type} [Fintype A] (a : CNumbering A)

/-- The four source symbols of literal tree-stack commands have contiguous numbers. -/
noncomputable def ltrNumbering : CNumbering Code.Ltr :=
  ⟨4, { toFun := fun v => ⟨ltr v, by rcases v with (⟨_ | _⟩ | _ | _) <;> decide⟩
        invFun := ![.bit false, .bit true, .node, .sep]
        left_inv := by rintro (⟨_ | _⟩ | _ | _) <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }⟩

@[simp] theorem letter_ltr : letter ltrNumbering = ltr := rfl

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def fixed (R : ℕ) : CNumbering (Option (Option (Fin R))) := (CNumbering.fin R).option.option

@[simp] theorem fixed_size (R : ℕ) : (fixed R).size = R+2 := rfl

end GeneratorSyntax.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxEntry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective initial addresses of the closed-program compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress

variable {A : Type} [Fintype A] (a : CNumbering A)

/-- A closed program enters at its root with no enclosing ties. -/
noncomputable def start (p : Prog A) : Prog.Pc (Prog.sites [] p) :=
  some ⟨([],p), Prog.sites_self p []⟩

/-- Register zero is present even when no instruction names it. -/
noncomputable def zeroStack (U : List (Prog.Loc A)) : Prog.Ix U :=
  some ⟨0, by simp [Prog.used]⟩

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

noncomputable abbrev UnitSites := Prog.sites [] p
noncomputable abbrev Data := Option (Prog.Sym (UnitSites p))
noncomputable abbrev Index := Option (Prog.Ix (UnitSites p))
noncomputable abbrev Control := Option (SM.PC (Prog.Sym (UnitSites p)) (Prog.Pc (UnitSites p)) (Prog.Ix (UnitSites p)))

noncomputable def entry : Control p := some (Sum.inl (start p))

noncomputable def symbol (v : A) : Data p := some (.inl v)

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical machines and transition tables of a register-bounded program family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet

variable {A : Type} [Fintype A] (a : CNumbering A)

noncomputable def dataNum (p : Prog A) : CNumbering (Data p) :=
  (symbols a (UnitSites p)).option

noncomputable def controlNum (p : Prog A) : CNumbering (Control p) :=
  (Generator.StackRows.pc (symbols a (UnitSites p)) (pcs a (UnitSites p))
    (Pack.stacks (UnitSites p))).option

@[simp] theorem blank_rank (p : Prog A) : ((dataNum a p).equiv none).val = 0 :=
  Generator.StackRows.option_none _

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPublic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Public bit-input and bit-output ROM for P192 tree-stack commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet

variable [Fintype IntegerMultiplication.Code.Ltr] {R : ℕ}

/-- The common register embedding sends source register zero to this tape. -/
noncomputable def fixedInput (hR : 0 < R) : Option (Option (Fin R)) := some (some ⟨0,hR⟩)

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxROM
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable literal ROM for a family of P192 programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet

variable {A : Type} [Fintype A] (a : CNumbering A) {R : ℕ}

noncomputable def blockCode (p : Prog A) : CommonAlphabet.Code (Data p) :=
  oneHot (dataNum a p).equiv none

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxSimulation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev FixedTapes (R : ℕ) := Option (Option (Fin R))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

/-- The two public heads accompany the padded source bank and its alignment tape. -/
noncomputable abbrev DigitIndex (R : ℕ) := Pipeline.Index (Option (FixedTapes R))

noncomputable abbrev DigitControl (R : ℕ) (p : Cmd) :=
  Pipeline.SourceControl (Data p) (Control p) (FixedTapes R) (blockCode ltrNumbering p).width

noncomputable def digitNum (R : ℕ) (p : Cmd) : CNumbering (DigitControl R p) :=
  let a := dataNum ltrNumbering p
  let q := controlNum ltrNumbering p
  let w := (blockCode ltrNumbering p).width
  CNumbering.pipeline a (CNumbering.controller a q (Padding.fixed R) w).align w

noncomputable def digitEntry (R : ℕ) (p : Cmd) : DigitControl R p :=
  Pipeline.sourceEntry (Data p) (Control p) (FixedTapes R) (blockCode ltrNumbering p).width

@[simp] theorem digitEntry_rank (R : ℕ) (p : Cmd) :
    ((digitNum R p).equiv (digitEntry R p)).val = 0 := rfl

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomDeck
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport of a bounded-deck clock to arbitrary parked decks

A finite program and its surrounding scope can inspect only a fixed finite
prefix of the register bank. Filling the other registers with their original
contents therefore preserves its exact clock and results.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code Space Filter

noncomputable def retain {A : Type} (R : ℕ) (extra d : Reg A) : Reg A :=
  fun i => if i < R then d i else extra i

theorem retain_update {A : Type} {R i : ℕ} (h : i < R)
    (extra d : Reg A) (x : List A) :
    retain R extra (Function.update d i x) = Function.update (retain R extra d) i x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [retain, h]
  · simp [retain, Function.update_of_ne e]

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationNativeEnvelope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted and reserve-priced runs of the same native mask frames -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReservePack

open IntegerMultiplication Code Adic Strip Packed Dims Space

/-- The original preparation clock covers every row, regardless of whether
the trailing reserve is wide enough to absorb the compact-header work. -/
noncomputable def envelopeClock {X : Type} (r : Regime X) (n B m : X → ℕ) (d : ℕ) (x : X) :=
  records n x * (packed B m x + (r.scale x+1)^d)

end Controlled.ReservePack

end NearSquareRoot
end Computability
end OAI
end


