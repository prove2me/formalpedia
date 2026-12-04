-- Prove2me | Definitions.hex_a5.hex_b2.Def_OAIQ684N008
-- name    : OAIQ684N008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:24:44.581549+00:00
-- url     : https://prove2.me/theorems/a5b26ff3-7625-533a-bdde-81a683919a24
-- title:
--   Definitions bundle OAIQ684N008 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 717 declarations of OpenAI's Lean: 292 definitions, 11 inductive types or structures, 2 instances and 412 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.BoxFin.addressDigits`, `OAI.Computability.NearSquareRoot.BoxFin.bitAddress`, `OAI.Computability.NearSquareRoot.BoxFin.digitSlot`, `OAI.Computability.NearSquareRoot.BoxFin.flatWalsh`, `OAI.Computability.NearSquareRoot.BoxFin.permutationSource`, `OAI.Computability.NearSquareRoot.BoxFin.scatter`, `OAI.Computability.NearSquareRoot.BoxFin.selectedPosition`, `OAI.Computability.NearSquareRoot.BoxFin.tagged`, `OAI.Computability.NearSquareRoot.BoxFin.validSlot`, `OAI.Computability.NearSquareRoot.BoxMaskProgram.mask`, `OAI.Computability.NearSquareRoot.ButterflyTask.expand`, `OAI.Computability.NearSquareRoot.ButterflyTask.makeHeader`, `OAI.Computability.NearSquareRoot.CRTTable.Native.controls`, `OAI.Computability.NearSquareRoot.CRTTable.Native.finite`, `OAI.Computability.NearSquareRoot.CRTTable.Native.targets`, `OAI.Computability.NearSquareRoot.CRTTable.Packed`, `OAI.Computability.NearSquareRoot.CRTTable.ParseState`, `OAI.Computability.NearSquareRoot.CRTTable.RowInput`, `OAI.Computability.NearSquareRoot.CRTTable.rawRows`, `OAI.Computability.NearSquareRoot.CRTTable.residualStep`, `OAI.Computability.NearSquareRoot.CRTTable.rowDot`, `OAI.Computability.NearSquareRoot.CRTTable.starts`, `OAI.Computability.NearSquareRoot.ChirpTable.OuterChirp.oriented`, `OAI.Computability.NearSquareRoot.ChunkArithmetic.accumulate`, `OAI.Computability.NearSquareRoot.ChunkArithmetic.extract`, `OAI.Computability.NearSquareRoot.ChunkControl.program`, `OAI.Computability.NearSquareRoot.ChunkLoop.ExactAt`, `OAI.Computability.NearSquareRoot.ChunkLoop.Operands`, `OAI.Computability.NearSquareRoot.ChunkLoop.State`, `OAI.Computability.NearSquareRoot.ChunkLoop.query`, `OAI.Computability.NearSquareRoot.ChunkLoop.step`, `OAI.Computability.NearSquareRoot.ChunkLoop.term`, `OAI.Computability.NearSquareRoot.ChunkLoop.update`, `OAI.Computability.NearSquareRoot.ChunkPhases.Bundle`, `OAI.Computability.NearSquareRoot.ChunkPhases.Calls`, `OAI.Computability.NearSquareRoot.ChunkPhases.digitQuery`, `OAI.Computability.NearSquareRoot.ChunkPhases.digitReply`, `OAI.Computability.NearSquareRoot.ChunkPhases.frame`, `OAI.Computability.NearSquareRoot.ChunkPhases.input`, `OAI.Computability.NearSquareRoot.ChunkPhases.output` and 263 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Interface`, `NearSquareRoot_BoundedProgramForget`, `NearSquareRoot_BoxFin`, `NearSquareRoot_BoxMaskProgram`, `NearSquareRoot_BoxScale`, `NearSquareRoot_BoxShape`, `NearSquareRoot_CRTControlledBudget`, `NearSquareRoot_CRTControlledCross`, `NearSquareRoot_CRTControlledEffectiveHighRow`, `NearSquareRoot_CRTControlledEffectiveRectPrep`, `NearSquareRoot_CRTControlledEffectiveRectRate`, `NearSquareRoot_CRTControlledEffectiveTemplate`, `NearSquareRoot_CRTControlledElementaryRun`, `NearSquareRoot_CRTControlledFlatGate`, `NearSquareRoot_CRTControlledFlatGateKey`, `NearSquareRoot_CRTControlledFlatSwapKey`, `NearSquareRoot_CRTControlledFlatSwapSchedule`, `NearSquareRoot_CRTControlledFlatSwaps`, `NearSquareRoot_CRTControlledMask`, `NearSquareRoot_CRTControlledPrefixClock`, `NearSquareRoot_CRTControlledPrefixCommand`, `NearSquareRoot_CRTControlledPrefixFlatten`, `NearSquareRoot_CRTControlledPrefixNamedRate`, `NearSquareRoot_CRTControlledPrefixPrepare`, `NearSquareRoot_CRTControlledReserve`, `NearSquareRoot_CRTControlledReserveConjugate`, `NearSquareRoot_CRTControlledReserveFactor`, `NearSquareRoot_CRTControlledReserveIndex`, `NearSquareRoot_CRTControlledReserveRulers`, `NearSquareRoot_CRTControlledReserveRun`, `NearSquareRoot_CRTControlledReserveSmall`, `NearSquareRoot_CRTControlledResidues`, `NearSquareRoot_CRTControlledRowControls`, `NearSquareRoot_CRTControlledRowPackets`, `NearSquareRoot_CRTControlledRowStreams`, `NearSquareRoot_CRTControlledSizes`, `NearSquareRoot_CRTControlledThree`, `NearSquareRoot_CRTControlledTrimmed`, `NearSquareRoot_CRTPositionBorrowRows`, `NearSquareRoot_CRTPositionClock`, `NearSquareRoot_CRTPositionEffectiveSweep`, `NearSquareRoot_CRTPositionFourCommand`, `NearSquareRoot_CRTPositionFourCommandCutoff`, `NearSquareRoot_CRTPositionFourCommandLarge`, `NearSquareRoot_CRTPositionFourCommandPrepare`, `NearSquareRoot_CRTPositionFourCommandWidths`, `NearSquareRoot_CRTPositionGuardRuler`, `NearSquareRoot_CRTPositionLayerTable`, `NearSquareRoot_CRTPositionNamedBranch`, `NearSquareRoot_CRTPositionPackedDispatch`, `NearSquareRoot_CRTPositionProgramGather`, `NearSquareRoot_CRTPositionProgramLift`, `NearSquareRoot_CRTPositionProgramPassAction`, `NearSquareRoot_CRTPositionProgramRowTransport`, `NearSquareRoot_CRTPositionProgramTableHeader`, `NearSquareRoot_CRTPositionReadRows`, `NearSquareRoot_CRTPositionRoundAction`, `NearSquareRoot_CRTPositionRowCommandLow`, `NearSquareRoot_CRTPositionRowCommandRun`, `NearSquareRoot_CRTPositionRowCommandScan`, `NearSquareRoot_CRTPositionSingletonStage`, `NearSquareRoot_CRTTableBoxRun`, `NearSquareRoot_CRTTableElimination`, `NearSquareRoot_CRTTableInput`, `NearSquareRoot_CRTTableInputRows`, `NearSquareRoot_CRTTableNativePlanGeometry`, `NearSquareRoot_CRTTableNativePlanSpec`, `NearSquareRoot_CRTTableNumericPorts`, `NearSquareRoot_CRTTablePackedAddress`, `NearSquareRoot_CRTTableSemantics`, `NearSquareRoot_CRTTree`, `NearSquareRoot_CommonRegisters`, `NearSquareRoot_CoprimeBox`, `NearSquareRoot_FixedCandidateArrays`, `NearSquareRoot_FixedCandidateBoxCutoff`, `NearSquareRoot_FixedCandidateCRTBudget`, `NearSquareRoot_FixedCandidateCRTBudgetNative`, `NearSquareRoot_FixedCandidateCRTDirectory`, `NearSquareRoot_FixedCandidateCRTDispatchCases`, `NearSquareRoot_FixedCandidateCRTEffectiveSweep`, `NearSquareRoot_FixedCandidateCRTHalfStageBounds`, `NearSquareRoot_FixedCandidateCRTHalfStageModel`, `NearSquareRoot_FixedCandidateCRTRouting`, `NearSquareRoot_FixedCandidateCRTStages`, `NearSquareRoot_FixedCandidateCRTSweep`, `NearSquareRoot_FixedCandidateEffectiveTask`, `NearSquareRoot_FixedCandidateFrame`, `NearSquareRoot_InterchangeBQuestLocal`, `NearSquareRoot_InterchangeROMAddressAffineWidthRestore`, `NearSquareRoot_InterchangeROMBinaryInterface`, `NearSquareRoot_InterchangeROMTableSpelling`, `NearSquareRoot_KernelAutomatonAdd`, `NearSquareRoot_KernelAutomatonCompose`, `NearSquareRoot_KernelAutomatonEquiv`, `NearSquareRoot_KernelAutomatonSeries`, `NearSquareRoot_KernelComputableAddress`, `NearSquareRoot_KernelComputableAddressLeaves`, `NearSquareRoot_KernelComputableAddressXor`, `NearSquareRoot_KernelComputableDyadicCoefficient`, `NearSquareRoot_KernelComputableMatrixBlock`, `NearSquareRoot_KernelComputableSelector`, `NearSquareRoot_KernelComputableTemplateSearch`, `NearSquareRoot_KernelComputableWidthCheck`, `NearSquareRoot_KernelEffectiveFamilyMapping`, `NearSquareRoot_KernelEffectiveFamilyProduct`, `NearSquareRoot_KernelEffectiveMixParameters`, `NearSquareRoot_KernelEffectiveMixScalar`, `NearSquareRoot_KernelPass`, `NearSquareRoot_KernelPassCertificate`, `NearSquareRoot_KernelPassComputableComposite`, `NearSquareRoot_KernelPassComputableEncode`, `NearSquareRoot_KernelPassComputableLeaves`, `NearSquareRoot_KernelPassComputablePacked`, `NearSquareRoot_KernelPassCutoff`, `NearSquareRoot_KernelPassLabelBank`, `NearSquareRoot_KernelPassLabelRepair`, `NearSquareRoot_KernelPassMix`, `NearSquareRoot_KernelPassMixValue`, `NearSquareRoot_KernelPassOuterCorrection`, `NearSquareRoot_KernelPassRectBinary`, `NearSquareRoot_KernelPassRectSum`, `NearSquareRoot_KernelPassSearch`, `NearSquareRoot_KernelPencilDyadicMix`, `NearSquareRoot_KernelPencilSpectralTable`, `NearSquareRoot_KernelScaleBank`, `NearSquareRoot_KernelScaleRecord`, `NearSquareRoot_KernelScaleStream`, `NearSquareRoot_KernelSelectorAlign`, `NearSquareRoot_KernelSelectorDecode`, `NearSquareRoot_KernelSelectorStream`, `NearSquareRoot_NamedPackedRate`, `NearSquareRoot_PhysicalWalshAgendaOps`, `NearSquareRoot_PhysicalWalshChecked`, `NearSquareRoot_PhysicalWalshCompileBank`, `NearSquareRoot_PhysicalWalshCompileSound`, `NearSquareRoot_PhysicalWalshContext`, `NearSquareRoot_PhysicalWalshGrid`, `NearSquareRoot_PhysicalWalshGridLeaves`, `NearSquareRoot_PhysicalWalshNodeEntry`, `NearSquareRoot_PhysicalWalshNodeHeader`, `NearSquareRoot_PhysicalWalshPlan`, `NearSquareRoot_PhysicalWalshXorOpcodeCommand`, `NearSquareRoot_PhysicalWalshXorReserve`, `NearSquareRoot_PrecisionBoundedMap`, `NearSquareRoot_PrecisionButterflyHeader`, `NearSquareRoot_PrecisionButterflyPrepare`, `NearSquareRoot_PrecisionButterflyRun`, `NearSquareRoot_PrecisionCartesian`, `NearSquareRoot_PrecisionDigitBox`, `NearSquareRoot_PrecisionGridQuantization`, `NearSquareRoot_PrecisionInvSqrtWord`, `NearSquareRoot_PrecisionMaskPacket`, `NearSquareRoot_PrecisionMaskedCarry`, `NearSquareRoot_PrecisionOuterChirp`, `NearSquareRoot_PrecisionPairRows`, `NearSquareRoot_PrecisionProductZip`, `NearSquareRoot_ScheduleChunkArithmetic`, `NearSquareRoot_ScheduleChunkControl`, `NearSquareRoot_ScheduleChunkLoop`, `NearSquareRoot_ScheduleChunkPhases`, `NearSquareRoot_ScheduleChunkProduct`, `NearSquareRoot_ScheduleChunkTask`, `NearSquareRoot_ScheduleGeneratorSyntaxDigit`, `NearSquareRoot_ScheduleGeneratorSyntaxDigitArenaBody`, `NearSquareRoot_ScheduleGeneratorSyntaxFamily`, `NearSquareRoot_ScheduleGeneratorSyntaxMultiplication`, `NearSquareRoot_ScheduleGeneratorSyntaxRelease`, `NearSquareRoot_ScheduleNamedLiftoff`, `NearSquareRoot_ScheduleRegisterAlignEffectiveMap`, `NearSquareRoot_ScheduleRegisterAlignEffectiveTable`, `NearSquareRoot_ScheduleRegisterAlignEffectiveTask`, `NearSquareRoot_ScheduleRegisterLookup`, `NearSquareRoot_ScheduleRegisterLoom`, `NearSquareRoot_ScheduleRegisterLoomDeck`, `NearSquareRoot_ScheduleRegisterSelect`, `NearSquareRoot_ScheduleRegisterSelectCore`, `NearSquareRoot_ScheduleRegisterSelectFinish`, `NearSquareRoot_ScheduleRegisterSelectLink`, `NearSquareRoot_ScheduleRegisterSelectRoute`, `NearSquareRoot_ScheduleRegisterTagFold`, `NearSquareRoot_ScheduleSchoolDispatch`, `NearSquareRoot_ScheduleSchoolIO`, `NearSquareRoot_ScheduleSchoolPrograms`, `NearSquareRoot_ScheduleSchoolRelease`, `NearSquareRoot_ScheduleSchoolSegments`, `NearSquareRoot_ScheduleSchoolStep`, `NearSquareRoot_ShortWordSpace`, `NearSquareRoot_ShortWordStack`, `NearSquareRoot_SynchronizedAddress`, `NearSquareRoot_SynchronizedAddressOrder`, `NearSquareRoot_SynchronizedBitAddress`, `NearSquareRoot_SynchronizedPackedPermutation`, `NearSquareRoot_SynchronizedPermutationBudgetRate`, `NearSquareRoot_SynchronizedPermutationBudgetTotal`, `NearSquareRoot_SynchronizedPermutationBudgetVolume`, `NearSquareRoot_SynchronizedPermutationConjugateCommand`, `NearSquareRoot_SynchronizedPermutationNativeFrame`, `NearSquareRoot_SynchronizedPermutationSweep`, `NearSquareRoot_SynchronizedPermutationSweepEffective`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveRetain`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveStages`, `NearSquareRoot_SynchronizedPhysicalBits`, `NearSquareRoot_SynchronizedPhysicalFiber`, `NearSquareRoot_SynchronizedRecordStream`, `NearSquareRoot_UniformMultiplicationRelease`.
--
--   **Imports.** It imports the published bundles `Def_Jacobsthal`, `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002`, `Def_OAIQ684E003` and `Def_OAIQ684E004`; the bundles `OAIQ684N000`, `OAIQ684N001` and `OAIQ684N002` of this split; the published statement `Theorems.Thm_OAI_Erdos970_Erdos970Final_erdos_970_quadratic`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N013`, `OAIQ684N014`, `OAIQ684N015` and `OAIQ684N016`; the statement `OAI_Computability_NearSquareRoot_PhaseTable_prepareDilationFromMultiplier_q684`.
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
import Definitions.hex_06.hex_a4.Def_Jacobsthal
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Definitions.hex_cb.hex_08.Def_OAIQ684N000
import Definitions.hex_41.hex_4d.Def_OAIQ684N001
import Definitions.hex_de.hex_6f.Def_OAIQ684N002
import Theorems.hex_61.hex_87.Thm_OAI_Erdos970_Erdos970Final_erdos_970_quadratic

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateBool _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

theorem unload (x : List Bool) (E : Env) :
    Does outList (outList::E) (send x).spell (x.map Ltr.bit) (5+12*x.length) := by
  induction x with
  | nil =>
    change Does _ _ (.bit false::[]) [] (1+(1+1+1+1))
    apply Does.br
    exact Prog.Run.pass
  | cons b x ih =>
    have h := Prog.Run.join (Prog.Run.again (i:=0) (Γ:=outList::E) (c:=outList) (by simp) ih) (Does.push _ (Ltr.bit b) _)
    -- 2 branches =8 plus join+again+push=4
    simp only [List.length_cons]
    rw [show 5+12*(x.length+1)=1+(1+1+1+(1+(1+1+1+(1+(1+(5+12*x.length))+1+1)))) by omega]
    apply Does.br .node
    apply Does.br (.bit b)
    exact h

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProgramForget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

/-- A bounded task yields the original task specification even for parked
decks whose heights have no finite common bound over infinitely many register
names. A fixed closed command touches only finitely many registers. -/
theorem forget {I : Type*} {time space : I → ℕ} {input output : I → Tree}
    (h : BoundedTask time space input output) : Code.Task time input output := by
  classical
  obtain ⟨c, C, cert⟩ := h
  apply Code.Task.make c C
  intro i r
  let : Fintype Ltr := ⟨{.node, .sep, .bit true, .bit false}, by
    intro a; cases a with
    | node | sep => simp
    | bit a => cases a <;> simp⟩
  let U := Prog.sites [] c
  let active := (Prog.used U).toFinset
  let localDeck : Deck := fun j => if j ∈ active then r j else []
  let base := active.sup (fun j => (letters r j).length)
  have hr : ∀ j, (letters localDeck j).length ≤ base := by
    intro j
    by_cases hj : j ∈ active
    · simpa [localDeck, letters, hj, base] using
        (Finset.le_sup (f := fun j => (letters r j).length) hj)
    · simp [localDeck, letters, hj]
  have localRun := (cert i [] localDeck base hr).fits
  obtain ⟨n, hn, run⟩ := localRun
  have f (x : Tree) : replaceOutside active (letters (pile 0 x localDeck)) (letters r) =
      letters (pile 0 x r) := by
    funext j
    have h0 : 0 ∈ active := by simp [active, Prog.used]
    by_cases hj : j = 0
    · subst j
      simp [replaceOutside, h0, letters, localDeck]
    · by_cases ha : j ∈ active <;>
        simp [replaceOutside, ha, letters, localDeck, hj]
  refine ⟨n, hn, ?_⟩
  have whole := outsideRun U run (fun _ ha => ha) (by intro i; simp) (letters r)
  exact (f (input i)) ▸ (f (output i)) ▸ whole

end Space.BoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxShape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The remainder axis of a densely occupied coprime box

A list of odd coprime moduli occupies the axes with a common padded width. The
address bits left over from division by that width form one fully occupied
power-of-two axis. Widths precede moduli in the resulting pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxShape

theorem valid_axes {k l : ℕ} (hl : 0 < l) (a : List ℕ)
    (hlen : a.length = k / l) (hsize : ∀ x ∈ a, 2 ≤ x ∧ x ≤ 2 ^ l)
    (hodd : ∀ x ∈ a, Odd x) (hcop : a.Pairwise Nat.Coprime)
    (hvol : (2 ^ l) ^ a.length ≤ 2 * a.prod) : Valid k l (axes k l a) := by
  have hsum : a.length * l + k % l = k := by
    simpa only [hlen, Nat.mul_comm (k / l)] using Nat.div_add_mod k l
  have hpow : 2 ^ k = (2 ^ l) ^ a.length * 2 ^ (k % l) := by
    conv_lhs => rw [← hsum, pow_add, Nat.mul_comm a.length l, pow_mul]
  have hmain : (a.map fun x => (l, x)).map Prod.snd = a := by simp [List.map_map]
  have hwidth : ((a.map fun x => (l, x)).map Prod.fst).sum = a.length * l := by
    simp [List.map_map, Function.comp_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold axes
    rw [List.map_append, List.sum_append, hwidth]
    split <;> simp_all
  · intro p hp
    obtain hp | hp := List.mem_append.mp hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ⟨hl, le_rfl, hsize x hx⟩
    · split at hp
      · simp at hp
      · rename_i hrem
        obtain rfl := List.mem_singleton.mp hp
        exact ⟨Nat.pos_of_ne_zero hrem, (Nat.mod_lt _ hl).le,
          Nat.one_lt_pow hrem (by decide), le_rfl⟩
  · unfold axes
    rw [List.map_append, hmain]
    split
    · simpa using hcop
    · simp only [List.map_cons, List.map_nil, List.pairwise_append,
        List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
      exact ⟨hcop, fun x hx => (hodd x hx).coprime_two_right.pow_right _⟩
  · unfold axes
    rw [List.length_append, List.length_map, hlen]
    split <;> simp
  · unfold axes
    rw [List.map_append, List.prod_append, hmain, hpow]
    have h := Nat.mul_le_mul_right (2 ^ (k % l)) hvol
    split <;> simp_all [Nat.mul_assoc]

/-- At a depth of the CRT tree, the union of all left children has at most
half of the axes. The possible short axis costs at most `l` extra bits in
the doubled control width. -/
theorem Valid.controlWidth {k l : ℕ} {box controls : List (ℕ × ℕ)}
    (hbox : Valid k l box) (hsub : controls.Sublist box)
    (hcount : 2 * controls.length ≤ box.length) :
    2 * (controls.map Prod.fst).sum ≤ k + l := by
  have hwidth := List.sum_le_card_nsmul (controls.map Prod.fst) l (by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact (hbox.axisBounds p (hsub.subset hp)).2.1)
  simp only [List.length_map, nsmul_eq_mul] at hwidth
  calc
    2 * (controls.map Prod.fst).sum ≤ 2 * (controls.length * l) :=
      Nat.mul_le_mul_left 2 hwidth
    _ = (2 * controls.length) * l := (Nat.mul_assoc ..).symm
    _ ≤ (k / l + 1) * l := Nat.mul_le_mul_right l (hcount.trans hbox.axisCount)
    _ ≤ k + l := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self k l) l

/-- A quarter of the padded address bits remain outside the controls as soon as
one full-width axis occupies at most half the address. -/
theorem Valid.controlFraction {k l : ℕ} {box controls : List (ℕ × ℕ)}
    (hbox : Valid k l box) (hsub : controls.Sublist box)
    (hcount : 2 * controls.length ≤ box.length) (hl : 2 * l ≤ k) :
    4 * (controls.map Prod.fst).sum ≤ 3 * k := by
  have := hbox.controlWidth hsub hcount
  omega

end BoxShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxFin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite cyclic and padded coordinates of a valid coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable (box : List (ℕ × ℕ))

variable {box} {k l : ℕ}

theorem pairwise (hb : BoxShape.Valid k l box) :
    Pairwise (fun i j => (modulus box i).Coprime (modulus box j)) := by
  have h := List.pairwise_map.mp hb.coprime
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact List.pairwise_iff_get.mp h i j hlt
  · exact (List.pairwise_iff_get.mp h j i hgt).symm

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxScale
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the densely occupied coprime box

The address has `k` bits. Take axes of width `20 * ⌈log₂ k⌉` and use the remaining
bits for a final binary axis. The interval of length `span k / k ^ 2` below each
full axis ceiling eventually contains any prescribed constant times `(k+1)²` cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxScale

theorem count_mul_le (k : ℕ) : count k * width k ≤ k :=
  Nat.div_mul_le_self _ _

theorem count_le (k : ℕ) : count k ≤ k := Nat.div_le_self ..

theorem pow_le_span (k : ℕ) : k ^ 20 ≤ span k := by
  rw [span_eq]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) k) 20

/-- Enough room below the padded ceiling for the quadratic Jacobsthal bound. -/
theorem room (C : ℕ) {k : ℕ} (hk : max 2 (4 * C) ≤ k) :
    C * (k + 1) ^ 2 ≤ span k / k ^ 2 := by
  have hk2 : 2 ≤ k := (le_max_left ..).trans hk
  have hC : 4 * C ≤ k := (le_max_right ..).trans hk
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega) (n := 2))).2
  calc
    C * (k + 1) ^ 2 * k ^ 2 ≤ C * (2 * k) ^ 2 * k ^ 2 := by gcongr; omega
    _ = (4 * C) * k ^ 4 := by ring
    _ ≤ k * k ^ 4 := Nat.mul_le_mul_right _ hC
    _ = k ^ 5 := by ring
    _ ≤ k ^ 20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ span k := pow_le_span _

end BoxScale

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

open BoxScale

theorem search_coprime {lo acc h : ℕ} (w : ∃ j ≤ h, (lo + j).Coprime acc) :
    (search lo acc h).Coprime acc := by
  induction h with
  | zero => simpa [search] using w
  | succ h ih =>
    simp only [search]
    split
    · assumption
    · rename_i miss
      apply ih
      obtain ⟨j, hj, hgood⟩ := w
      exact ⟨j, by by_contra! hlarge; exact miss (by rwa [show h + 1 = j by omega]), hgood⟩

theorem window_fits {k : ℕ} (hk : 2 ≤ k) : 2 * k * window k ≤ span k := by
  calc
    2 * k * window k ≤ k ^ 2 * window k := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ span k := Nat.mul_div_le ..

theorem span_lower {k : ℕ} (hk : 2 ≤ k) : 2 ≤ span k - window k := by
  have h₁ : 4 * window k ≤ span k := le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 2 * k)) (window_fits hk)
  have h₂ : 4 ≤ span k := by
    exact (show 4 ≤ 2 ^ 20 by decide).trans ((Nat.pow_le_pow_left hk 20).trans (pow_le_span k))
  omega

theorem fullAxes_mem {k m a : ℕ} (ha : a ∈ fullAxes k m) :
    span k - window k ≤ a ∧ a ≤ span k := by
  have hw : window k ≤ span k := Nat.div_le_self ..
  induction m with
  | zero => simp [fullAxes] at ha
  | succ m ih =>
    rw [fullAxes, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simpa [Nat.sub_add_cancel hw] using search_mem (span k - window k) (2 * (fullAxes k m).prod) (window k)
    · exact ih ha

theorem next_witness {k m b : ℕ} (hk : 2 ≤ k) (hm : m ≤ count k)
    (hjac : Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound (k+1) b)
    (hb : b ≤ window k) :
    ∃ j ≤ window k, (span k - window k + j).Coprime (2 * (fullAxes k m).prod) := by
  let as := fullAxes k m
  have ha : 0 < 2 * as.prod := Nat.mul_pos (by decide) <| List.prod_pos fun a h =>
    lt_of_lt_of_le (by omega : 0 < 2) ((span_lower hk).trans (fullAxes_mem h).1)
  have hpow : (2 : ℕ) * as.prod ≤ 2^(k+1) := by
    calc
      2 * as.prod ≤ 2 * (span k)^m := Nat.mul_le_mul_left _ (by
        simpa [as] using List.prod_le_pow_card as (span k) (fun a h => (fullAxes_mem h).2))
      _ = 2 * 2 ^ (width k * m) := by rw [span, pow_mul]
      _ ≤ 2 * 2 ^ k := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right _ hm).trans (count_mul_le k)
      _ = 2 ^ (k+1) := by rw [pow_succ, mul_comm]
  obtain ⟨j, hj, hgood⟩ := hjac _ ha (prime_count_of_size ha hpow) ((span k - window k : ℕ) : ℤ)
  refine ⟨j, by omega, ?_⟩
  simpa only [← Int.natCast_add, Int.natAbs_natCast] using hgood

theorem fullAxes_of_bound {k b : ℕ} (hk : 2 ≤ k)
    (hjac : Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound (k+1) b) (hb : b ≤ window k)
    (m : ℕ) (hm : m ≤ count k) :
    (fullAxes k m).Pairwise Nat.Coprime ∧ ∀ a ∈ fullAxes k m, Odd a := by
  induction m with
  | zero => simp [fullAxes]
  | succ m ih =>
    have hprev : m ≤ count k := by omega
    obtain ⟨hpair, hodd⟩ := ih hprev
    have hnew := Nat.coprime_mul_iff_right.mp <| search_coprime <| next_witness hk hprev hjac hb
    simp only [fullAxes, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨fun a ha => hnew.2.of_dvd_right (List.dvd_prod ha), hpair⟩,
      Nat.coprime_two_right.mp hnew.1, hodd⟩

/-- For every sufficiently large address width the executable gcd search succeeds on every axis. -/
theorem eventually_fullAxes : ∃ K : ℕ, ∀ k ≥ K,
    (fullAxes k (count k)).Pairwise Nat.Coprime ∧ ∀ a ∈ fullAxes k (count k), Odd a := by
  obtain ⟨C, _, hC⟩ := Erdos970.Erdos970Final.erdos_970_quadratic
  refine ⟨max 2 (4 * ⌈C⌉₊), ?_⟩
  intro k hk
  obtain ⟨m, hjac, hm⟩ := hC (k+1) (by omega)
  apply fullAxes_of_bound ((le_max_left ..).trans hk) hjac _ _ (le_refl _)
  apply le_trans _ (room ⌈C⌉₊ hk)
  exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (sq_nonneg _))

/-- The same executable box construction works at every sufficiently large size. -/
theorem eventually_valid : ∃ K : ℕ, ∀ k ≥ K, BoxShape.Valid k (width k) (box k) := by
  obtain ⟨K, hK⟩ := eventually_fullAxes
  refine ⟨max K 2, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := (le_max_right ..).trans hk
  have hvalid := hK k ((le_max_left ..).trans hk)
  refine BoxShape.valid_axes (width_pos hk2) _ (length_fullAxes ..) ?_ hvalid.2 hvalid.1 ?_
  · exact fun a h => ⟨(span_lower hk2).trans (fullAxes_mem h).1, (fullAxes_mem h).2⟩
  · refine box_half_occupied _ (span k) (window k) k (Nat.pow_pos (by decide : 0 < 2)) ?_ (window_fits hk2) ?_
    · simpa using count_le k
    · exact fun a h => (fullAxes_mem h).1

end CoprimeBox

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape linear-time generation of the entire validity mask

Starting from the unary address width, perform the polynomial gcd search for the
CRT directory and expand it into the physical array's Boolean mask. The finite
exception in the Jacobsthal proof concerns the assurance of a valid directory;
its nonconstructive threshold is absent from the command the compiler runs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskProgram

open IntegerMultiplication Code BoxScale CoprimeBox

/-- The Boolean array in the same order as the physical records. -/
noncomputable def mask (k : ℕ) : List Bool := BoxOrder.expand (BoxOrder.shape (box k))

end BoxMaskProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging control-table work to aligned payloads

A P192 `Breeze` may spend a polynomial in the descriptor scale at *each* record. We keep
the number of packed low bits variable through the proof of the program. After obtaining
its fixed polynomial degree, collapsing sufficiently many unchanged positions into the
payload pays for this work without increasing total stream volume.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Code

theorem payload_capacity (D k R : ℕ) (hR : 0 < R) :
    (k+1)^D ≤ 2^(payloadBits D k) * R := by
  unfold payloadBits
  rw [Nat.mul_comm D, Nat.pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (k+1)) D).trans
    (Nat.le_mul_of_pos_right _ hR)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledMask
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Grid.t_len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed XOR of a computed Boolean control vector

The virtual chunk encodes one Boolean per segment and has zero in every other
position. A polynomial-time program constructs its actual P192 badge. Supplying
this program to the two-chunk row operation gives simultaneous XOR at the
designated target bits, preserving all other address fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Loom

noncomputable def zeroDigits (t : Tally) : Raw 2 := t.map (fun _ => (0 : Fin 2))


noncomputable def zeroBlock : (n : ℕ) → Block 2 n
  | 0 => ()
  | n+1 => Adic.head 0 (zeroBlock n)

theorem most_zeroBlock (n : ℕ) : most (zeroBlock n) = zeroDigits (tally n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 :: most (zeroBlock n) = _
    rw [ih]
    simp [zeroDigits, tally, List.replicate_succ]

theorem other_maskDigit (a : Fin 2) (b : Bool) :
    Packed.other a (maskDigit b) = maskDigit (Bool.xor (title a) b) := by
  fin_cases a <;> cases b <;> decide

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledResidues
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

theorem residuePass_lt {n g : ℕ} (hg : 0 < g) (j : Fin n) : residuePass g j < 3*g := by
  unfold residuePass
  split_ifs with h
  · have := Nat.mod_lt j.val hg; omega
  · omega

/-- Index `n` selects zero in a source word of length `n`. -/
noncomputable def selectBits (x : List Bool × List Tally) : List Bool :=
  x.2.map (fun t => (x.1.drop t.length).headD false)

theorem selectBits_ofFn {n i : ℕ} (w : Fin n → Bool) (src : Fin i → Option (Fin n)) :
    selectBits (List.ofFn w, List.ofFn fun j => tally ((src j).map Fin.val |>.getD n)) =
      List.ofFn (fun j => ((src j).map w).getD false) := by
  unfold selectBits
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, tally_length]
  cases h : src j with
  | none => simp
  | some b =>
    simp [List.headD_eq_head?_getD, List.head?_drop]

end Controlled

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

theorem guardWidth_pays {k extent i : ℕ} (he : extent ≤ k) (hi : i ≤ k) :
    (3*extent+1)*(32*i) ≤ 2^(guardWidth k) := by
  have h := Nat.le_pow_clog (b := 2) (by decide) (k+1)
  calc
    _ ≤ 128 * (k+1)^2 := by
      have e := Nat.mul_le_mul (show 3*extent + 1 ≤ 4*(k+1) by omega)
        (show 32*i ≤ 32*(k+1) by omega)
      nlinarith
    _ ≤ 128 * (2^(Nat.clog 2 (k+1)))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by simp [guardWidth, Nat.pow_add, Nat.mul_comm 2 (Nat.clog 2 (k+1)), Nat.pow_mul]

/-- A fixed reciprocal fraction accommodates both the guarded chunks' guide width
and any fixed polynomial degree from the program's per-record overhead. -/
theorem eventually_batch_reserves (j d reserve : ℕ) :
    ∀ᶠ k : ℕ in atTop, 8*j*guardWidth k ≤ k ∧
      payloadBits d k + payloadBits reserve k ≤ k / (4*(j+1)) := by
  filter_upwards [eventually_clog_fits (72*j), eventually_clog_fits ((d+reserve)*(4*(j+1))),
    eventually_ge_atTop (1:ℕ)] with k hG hR hk
  have hp : 1 ≤ Nat.clog 2 (k+1) := by
    by_contra! h
    have b := Nat.le_pow_clog (b := 2) (by decide) (k+1)
    rw [show Nat.clog 2 (k+1)=0 by omega, Nat.pow_zero] at b
    omega
  constructor
  · unfold guardWidth
    have h := Nat.mul_le_mul_left (56*j) hp
    nlinarith
  · apply (Nat.le_div_iff_mul_le (by positivity)).2
    simpa only [payloadBits, ← Nat.add_mul, mul_assoc, Nat.mul_comm (Nat.clog 2 (k+1))] using hR

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledTrimmed
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip

noncomputable section

noncomputable def trimCast (p N g s r h : ℕ) (fit : r+h ≤ N) :=
  castN 2 _ _ (trimmedWidth p N g s r h fit)

theorem castLeast {n m : ℕ} (e : n = m) (x : Block 2 n) :
    least ((castN 2 n m e).cast x) = least x := by subst m; rfl

theorem castLeastSymm {n m : ℕ} (e : n = m) (x : Block 2 m) :
    least ((castN 2 n m e).cast.symm x) = least x := by subst m; rfl

theorem tallyJoin (a b : ℕ) : tally a ++ tally b = tally (a+b) := by
  simp only [tally, List.replicate_add]

theorem shiftedSelectorHeader {X : Type} {r : Regime X} {i p top : X → ℕ}
    (src : (x : X) → Fin (i x) → Option (Fin (p x))) (ht : r.Has (tally ∘ top))
    (hs : r.Has fun x => List.ofFn fun j => tally (((src x j).map Fin.val).getD (p x))) :
    r.Has fun x => List.ofFn fun j =>
      tally ((((src x j).map (trimPort (top x))).map Fin.val).getD (p x + top x)) := by
  have push : Poly (fun t : Tally × List Tally => t.2.map (fun k => k ++ t.1)) :=
    Poly.push [] [] (Easy.exchange.compose (Easy.append (X := Unit))).poly
  have h := (ht.pair hs).thenDo push
  convert h using 2 with x
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  cases e : src x j <;> simp [e, trimPort, tallyJoin]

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

/-- Perform the three XORs of an exchange, targeting the second, first and second rows. -/
noncomputable def exchangeRows (firstRead secondRead : B → Option B)
    (w : (B → Bool) × (B → Bool)) : (B → Bool) × (B → Bool) :=
  let second := xorFrom secondRead w.1 w.2
  let first := xorFrom firstRead second w.1
  (first, xorFrom secondRead first second)

/-- Replacing each selected bit by its source bit describes the net effect of the exchange. -/
noncomputable def copyFrom (read : B → Option B) (src dst : B → Bool) (i : B) : Bool :=
  match read i with
  | none => dst i
  | some j => src j

theorem exchangeRows_eq (firstRead secondRead : B → Option B)
    (inverse : ∀ i j, firstRead i = some j ↔ secondRead j = some i)
    (w : (B → Bool) × (B → Bool)) :
    exchangeRows firstRead secondRead w =
      (copyFrom firstRead w.2 w.1, copyFrom secondRead w.1 w.2) := by
  apply Prod.ext
  · funext i
    cases e : firstRead i with
    | none => simp [exchangeRows, xorFrom, copyFrom, e]
    | some j =>
      have h := (inverse i j).mp e
      cases e1 : w.1 i <;> cases e2 : w.2 j <;> simp [exchangeRows, xorFrom, copyFrom, e, h, e1, e2]
  · funext j
    cases h : secondRead j with
    | none => simp [exchangeRows, xorFrom, copyFrom, h]
    | some i =>
      have e := (inverse i j).mpr h
      cases e1 : w.1 i <;> cases e2 : w.2 j <;> simp [exchangeRows, xorFrom, copyFrom, e, h, e1, e2]

variable [LinearOrder B]

/-- Nine directed XORs implement the local position involution on the first
row. All second-row data are restored, regardless of their initial values. -/
theorem borrowRows_correct (q : Equiv.Perm B) (hq : Function.Involutive q) (C D : B → Bool) :
    exchangeRows (borrowIdRead q) (borrowIdRead q)
      (exchangeRows (borrowDownRead q) (borrowUpRead q)
        (exchangeRows (borrowIdRead q) (borrowIdRead q) (C,D))) = (C ∘ q,D) := by
  simp only [exchangeRows_eq _ _ (borrowId_inverse q), exchangeRows_eq _ _ (borrowPartner_inverse q hq)]
  apply Prod.ext <;> funext i
  all_goals
    by_cases lt : i < q i
    · have ge := lt.not_gt
      simp only [copyFrom, borrowUpRead, borrowDownRead, borrowIdRead, hq i, lt, ge, ite_true, if_true,
        ite_false, if_false, Function.comp_apply]
    · by_cases gt : q i < i
      · simp only [copyFrom, borrowUpRead, borrowDownRead, borrowIdRead, hq i, lt, gt, ite_true, if_true,
          ite_false, if_false, Function.comp_apply]
      · have eq : q i = i := le_antisymm (le_of_not_gt lt) (le_of_not_gt gt)
        simp [copyFrom, borrowUpRead, borrowDownRead, borrowIdRead, eq]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledCross
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip

noncomputable section

theorem crossFit {N G r : ℕ} (hG : 0 < G) (fit : r+G ≤ N) :
    r + cap (slots N G r) (G-1) 0 ≤ N := by
  have h₁ : 1 ≤ (N-r)/G := (Nat.le_div_iff_mul_le hG).2 (by omega)
  have h₂ := Nat.div_mul_le_self (N-r) G
  simp only [cap,width,Nat.add_zero,slots,Nat.sub_add_cancel hG,
    Nat.sub_add_cancel h₁]
  omega

theorem middleControl {N G r : ℕ} (read : Fin N → Option (Fin N))
    (hg : 0 < G) (hr : r < G) (j : Fin N) :
    crossControl read G r (N+j) = if residuePass G j = r then read j else none := by
  by_cases bound : j.val + 2*G ≤ N
  · simp only [residuePass,ite_eq_left bound]
    by_cases rem : j.val%G = r
    · have eq := Nat.div_add_mod' j.val G
      rw [rem] at eq
      have e : N + j.val - (N+r) = (j.val/G)*G := by omega
      have div : (N+j.val-(N+r))/G = j.val/G := by rw [e,Nat.mul_div_cancel _ hg]
      have mod : (N+j.val-(N+r))%G = 0 := by rw [e]; simp
      have q := residue_slot hg j bound
      rw [rem] at q
      have h := lowRead_of_slot read G r (N+j) ⟨by omega,div ▸ q,mod⟩
      simpa [rem,lowRead,j.isLt,bound] using h
    · rw [ite_eq_right rem]
      unfold crossControl
      dsimp only
      split
      · rename_i h
        have e := Nat.div_add_mod' (N+j.val-(N+r)) G
        rw [h.2.2,Nat.add_zero] at e
        have pos : j.val = r+((N+j.val-(N+r))/G)*G := by omega
        have m := congrArg (· % G) pos
        simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr] at m
        exact (rem m).elim
      · rfl
  · have neq : residuePass G j ≠ r := by simp [residuePass,bound]; omega
    rw [ite_eq_right neq]
    unfold crossControl
    dsimp only
    split
    · rename_i h
      have e := Nat.div_add_mod' (N+j.val-(N+r)) G
      rw [h.2.2,Nat.add_zero] at e
      have pos : r+((N+j.val-(N+r))/G)*G = j.val := by omega
      simp [crossRead,pos,lowRead,bound]
    · rfl

theorem noFit_pass {N G r : ℕ} (hr : r < G) (no : ¬ r+G ≤ N) (j : Fin N) :
    residuePass G j ≠ r := by
  have noLow : ¬ j.val+2*G ≤ N := by omega
  simp [residuePass,noLow]; omega

open IntegerMultiplication.Staff

noncomputable abbrev SlotHeader := Tally × Tally × Tally × List Tally
noncomputable abbrev SlotInput := SlotHeader × Tally
noncomputable def slotIndex (q : SlotInput) := q.1.2.2.1.length + q.2.length * q.1.2.1.length
noncomputable def slotCode (q : SlotInput) : Tally :=
  if q.1.1.length < slotIndex q + 2*q.1.2.1.length then q.1.1
  else (q.1.2.2.2.drop (slotIndex q)).headD []

theorem slotCode_poly : Poly slotCode := by
  let reg : Regime SlotInput := ⟨size,send,Dom.base _⟩
  have num (f : SlotInput → Tally) (h : Poly f) : Realizes reg (fun q => (f q).length) := by
    change Poly (fun q => tally (f q).length)
    simpa only [recover_tally] using h
  have n := num (fun q => q.1.1) (by fun_prop)
  have g := num (fun q => q.1.2.1) (by fun_prop)
  have r := num (fun q => q.1.2.2.1) (by fun_prop)
  have a : Realizes reg slotIndex := r.plus ((num Prod.snd Easy.snd.poly).times g)
  have c := a.plus ((Realizes.fix 2).times g)
  have hb : Poly (fun q : SlotInput => decide (q.1.1.length < slotIndex q + 2*q.1.2.1.length)) := by
    have h := (Regime.Has.pair n c).ez (Iter.small_easy (X := Unit) (Y := Unit))
    change Poly _ at h
    simpa only [Function.comp_def,Iter.small,tally_length] using h
  have cut := ((show Poly (fun q => tally (slotIndex q)) from a).pair
    (show Poly (fun q : SlotInput => q.1.2.2.2) by fun_prop)).compose (easy_cut Easy.identity).poly
  have get := cut.sndCompose.compose (Iter.leader ([] : Tally)).poly
  have sel := Poly.choose hb (show Poly (fun q : SlotInput => q.1.1) by fun_prop) get
  convert sel using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  by_cases e : q.1.1.length < slotIndex q + 2*q.1.2.1.length <;>
    simp [slotCode,e,cutLists]

theorem slotCode_valid {N G r : ℕ} (hg : 0 < G) (read : Fin N → Option (Fin N))
    (q : Fin (slots N G r)) :
    slotCode ((tally N,tally G,tally r,List.ofFn fun j => tally (((read j).map Fin.val).getD N)),tally q.rev.val) =
      tally (((crossRead read G r q).map Fin.val).getD N) := by
  unfold slotCode slotIndex crossRead lowRead
  simp only [tally_length]
  by_cases low : r+q.rev.val*G+2*G ≤ N
  · have lt : r+q.rev.val*G < N := by omega
    have both := And.intro lt low
    simp only [ite_eq_right (Nat.not_lt.mpr low),dite_eq_left both,
      List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn,dite_eq_left lt,Option.getD_some]
  · have bad : ¬(r+q.rev.val*G < N ∧ r+q.rev.val*G+2*G ≤ N) := fun h => low h.2
    rw [ite_eq_left (Nat.lt_of_not_ge low),dite_eq_right bad]
    rfl

theorem crossReadHeader {X : Type} {R : Regime X} (N G r : X → ℕ)
    (read : (x : X) → Fin (N x) → Option (Fin (N x))) (hg : ∀ x, 0 < G x)
    (hN : Realizes R N) (hG : Realizes R G) (hr : Realizes R r)
    (tab : R.Has fun x => List.ofFn fun j => tally (((read x j).map Fin.val).getD (N x))) :
    R.Has fun x => List.ofFn fun j => tally (((crossRead (read x) (G x) (r x) j).map Fin.val).getD (N x)) := by
  have si : Realizes R (fun x => slots (N x) (G x) (r x)) :=
    (((hN.minused hr).dividing hG).minused (Realizes.fix 1))
  have q := ((Regime.Has.pair hN (Regime.Has.pair hG (Regime.Has.pair hr tab))).pair
    (Regime.Has.thenDo si (Iter.poly_line.compose Easy.reverse.poly))).thenDo
      (Poly.push ([],[],[],[]) [] slotCode_poly)
  convert q using 2 with x
  simp only [polyPush,Function.comp_apply]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hj₀ : j < slots (N x) (G x) (r x) := by simpa only [List.length_ofFn] using hj
    let ix : Fin (slots (N x) (G x) (r x)) := ⟨j,hj₀⟩
    rw [List.getElem_ofFn]
    change tally (((crossRead (read x) (G x) (r x) ix).map Fin.val).getD (N x)) = _
    rw [← slotCode_valid (r := r x) (hg x) (read x) ix]
    simp only [Iter.lineup,List.getElem_map,List.getElem_reverse,List.getElem_ofFn,
      List.length_ofFn,tally_length,Fin.rev,Fin.val_cast,ix]
    congr 3
    omega

/-- The actual guarded chunk width used on this residue. -/
noncomputable def crossExtent (N G r : ℕ) := cap (slots N G r) (G-1) 0

theorem crossSparse {N G r k : ℕ} (hg : 0 < G) (fit : r+G ≤ N) (hn : N ≤ k) (guard : guardWidth k ≤ G) :
    (3 * crossExtent N G r + 1) * (32 * slots N G r) ≤ 2 ^ width (G-1) 0 := by
  have he : crossExtent N G r ≤ k := by have := crossFit hg fit; unfold crossExtent; omega
  have hi : slots N G r ≤ k := by have := Nat.div_le_self (N-r) G; unfold slots; omega
  have h := guardWidth_pays he hi
  exact h.trans (Nat.pow_le_pow_right (by decide) (show guardWidth k ≤ width (G-1) 0 by
    unfold width; omega))

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledElementaryRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear time and space for a two-position operation on whole records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Thin
open NearSquareRoot.Space

noncomputable abbrev ElementLayout {I : Type} (p g b : I → ℕ) i :=
  (Series.natural (p i)).cart ((Series.natural 2).cart ((Series.natural (g i)).cart
    ((Series.natural 2).cart (Series.natural (b i)))))

noncomputable def elementRulers {I : Type} (p g b : I → ℕ) (i : I) := (tally (p i), tally (g i), tally (b i))

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placement of two MSF operands into the padded coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Brief

noncomputable abbrev ValidShape (n : ℕ) :=
  BoxShape.Valid (addressBits n) (BoxScale.width (addressBits n)) (CoprimeBox.box (addressBits n))

end DigitPacking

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

theorem controlFraction {k l : ℕ} {box : List (ℕ × ℕ)}
    (hb : BoxShape.Valid k l box) (t : ℕ) (hl : 2*l ≤ k) :
    4 * ((controls t box).map Prod.fst).sum ≤ 3*k :=
  hb.controlFraction (controls_sublist ..) (twice_controls_length_le ..) hl

end CRTTree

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

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem extract_field (t : Fin (2^k)) (i : Fin box.length) :
    (field hb i ((recordIndex hb).symm t i)).val =
      (t.val / 2^(offset i)) % (2^(box.get i).1) := by
  change (field hb i ((field hb i).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  change t.val / (∏ j : Fin i.val, 2^(box.get (Fin.castLE i.isLt.le j)).1) %
    2^(box.get i).1 = _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddressOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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


variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

/-- Tape slot occupied by the digit of unpadded mixed-radix rank `t`. -/
noncomputable def digitSlot (t : Fin (∏ i, modulus box i)) : Fin (2^k) :=
  recordIndex hb (SynchronizedPadding.occupied (fun i => Fin (padding box i))
    (fun i => ZMod.finEquiv _ (finPiFinEquiv.symm t i)))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecordStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Record streams for the padded tensor

The mask produced by the shape recursion agrees position by position with the
occupied tensor. The linear-time record expansion and compacting passes can
therefore consume and return the dense mixed-radix digit list in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

/-- Test each bit field of the flat physical address against the axis bound. -/
noncomputable def validSlot (t : Fin (2^k)) : Bool := decide (∀ i : Fin box.length,
    (t.val / 2^(offset i)) % 2^(box.get i).1 < modulus box i)

/-- Enumerate any physical array with its validity tags. -/
noncomputable def tagged {A : Type} (g : Fin (2^k) → A) : List (Bool × A) :=
  (List.finRange (2^k)).map (fun t => (validSlot (box := box) t, g t))

/-- Scatter dense digits to padded physical positions with a fixed fill record. -/
noncomputable def scatter {A : Type} (pad : A) (f : Fin (∏ i, modulus box i) → A) :
    Fin (2^k) → A := Function.extend (digitSlot hb) f (fun _ => pad)

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordStack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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

/-- Simulate a stack machine, preserving the absolute bottom address of every stack. -/
theorem simulateWithBottom {m : Rule A Q I} {x y : Config A Q I} {n : ℕ}
    (run : Trace (advance m) x n y) (T : I → Tape (Option A)) (repr : faithful x.stack T) :
    ∃ T', faithful y.stack T' ∧
      (∀ i, (T' i).pos + ((y.stack i).length : ℤ) =
        (T i).pos + ((x.stack i).length : ℤ)) ∧
      Trace (TM.advance (toTM m)) ⟨.inl x.pc, T⟩ (2*n) ⟨.inl y.pc, T'⟩ := by
  induction run generalizing T with
  | nil x =>
    exact ⟨T, repr, fun _ => rfl, by simp only [Nat.mul_zero]; exact Trace.nil _⟩
  | @cons x u y n step _ ih =>
    cases op : m x.pc (tops x) with
    | none => simp [advance, op] at step
    | some cmds =>
      simp only [advance, op, Option.map_some, Option.some.injEq] at step
      subst u
      let first : I → Tape (Option A) := fun i => (T i).apply ((cmds.2 i).first ((T i).view 0))
      let next : I → Tape (Option A) := fun i =>
        (first i).apply ((cmds.2 i).second ((first i).view 0))
      have read_tops : (fun i => (T i).view 0) = tops x := by
        funext i
        rw [repr, display_top]
        rfl
      have move₁ : TM.advance (toTM m) ⟨.inl x.pc, T⟩ = some ⟨.inr cmds, first⟩ := by
        simp [TM.advance, toTM, read_tops, op, first]
      have move₂ : TM.advance (toTM m) ⟨.inr cmds, first⟩ = some ⟨.inl cmds.1, next⟩ := rfl
      obtain ⟨T', end_repr, bottom, suffix⟩ := ih next fun i =>
        (cmds.2 i).represent_perform (T i) (x.stack i) (repr i)
      refine ⟨T', end_repr, fun i => (bottom i).trans
        (action_bottom (cmds.2 i) (T i) (x.stack i) (repr i)), ?_⟩
      rw [show 2 * (1 + n) = 1 + (1 + 2 * n) by omega]
      exact .cons move₁ (.cons move₂ suffix)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite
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

/-- Space of a compiled stack measured at an arbitrary physical prefix.
The additive cell on either side permits odd-time intermediate configurations. -/
theorem stack_fence {A Q I : Type} {m : SM.Rule A Q I} {x y : SM.Config A Q I} {n : ℕ}
    (run : Trace (SM.advance m) x n y)
    (T : I → TM.Tape (Option A)) (repr : SM.faithful x.stack T)
    (i : I) (capacity : ℕ)
    (space : ∀ {k u}, k ≤ n → Trace (SM.advance m) x k u → (u.stack i).length ≤ capacity)
    {t : ℕ} {z : TM.Config (Option A) (SM.PC A Q I) I} (ht : t ≤ 2*n)
    (segment : Trace (TM.advance (SM.toTM m)) ⟨.inl x.pc, T⟩ t z) :
    let bottom := (T i).pos + ((x.stack i).length : ℤ)
    bottom - capacity - 1 ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ bottom + 1 := by
  have k_le : t / 2 ≤ n := by omega
  obtain ⟨u, sub, _⟩ := trace_split run k_le
  obtain ⟨U, _, bottom, even⟩ := simulateWithBottom sub T repr
  obtain ⟨v, head, tail⟩ := trace_split (k := 2*(t/2)) segment (by omega)
  have eq := trace_endpoint_unique head even
  subst v
  have end_pos := head_excursion tail i
  have fit := space k_le sub
  have B := bottom i
  change (U i).pos - ((t - 2 * (t / 2) : ℕ) : ℤ) ≤ (z.tape i).pos ∧
    (z.tape i).pos ≤ (U i).pos + ((t - 2 * (t / 2) : ℕ) : ℤ) at end_pos
  dsimp only
  omega

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical space of the released stack machine

The completed implementation first simulates the stack transitions. It then
switches to the output routine and drains the answer stack onto a fresh tape.
Both parts contribute to the visited cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication

/-- Release an actual stack computation, including the final output copy,
while bounding every head's absolute coordinates at every prefix. -/
theorem complete_run_fence {A Q I : Type} [DecidableEq I] [Fintype I]
    {n H : ℕ} {i k : I} {s : List A} {q} {g : SM.Rule A Q I} {x}
    (h : Trace (SM.advance g) (SM.origin q i s) n x) (hg : SM.advance g x = none)
    (height : ∀ {u z}, u ≤ n → Trace (SM.advance g) (SM.origin q i s) u z →
      ∀ j, (z.stack j).length ≤ H) :
    let load : Option I → TM.Tape (Option A) := fun j => if j = some i
      then TM.Tape.loaded none (s.map some) else TM.Tape.loaded none []
    let init : TM.Config _ _ _ := ⟨some (Sum.inl q), load⟩
    let time := 2 * n + 1 + (x.stack k).length
    ∃ done, Trace (TM.advance (SM.complete k g)) init time done ∧
      TM.advance (SM.complete k g) done = none ∧
      TM.whole none ((x.stack k).map some) (done.tape none) ∧
      ∀ u ≤ time, ∀ z, Trace (TM.advance (SM.complete k g)) init u z →
        ∀ j, -2 * (H : ℤ) - 2 ≤ (z.tape j).pos ∧ (z.tape j).pos ≤ 2 * (H : ℤ) + 2 := by
  let blank : TM.Tape (Option A) := TM.Tape.loaded none []
  let tape : I → TM.Tape (Option A) := fun j =>
    if j = i then TM.Tape.loaded none (s.map some) else blank
  let stackInit : TM.Config (Option A) (SM.PC A Q I) I := ⟨.inl q, tape⟩
  have rep : SM.faithful (SM.origin q i s).stack tape := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [SM.origin, tape] using SM.display_loaded s
    · simpa [SM.origin, tape, hj, blank] using SM.display_loaded ([] : List A)
  obtain ⟨T, _, full⟩ := SM.simulate h tape rep
  have sim : Trace (TM.advance (SM.toTM g)) stackInit (2*n) ⟨.inl x.pc, T⟩ := full
  let init := SM.configOut stackInit blank
  have eqInit : init = TM.Config.mk (some (Sum.inl q)) (fun j =>
      if j = some i then TM.Tape.loaded none (s.map some) else blank) := by
    unfold init SM.configOut
    congr 1
    funext j
    cases j <;> simp [stackInit, tape]
  dsimp only
  change ∃ done, _
  obtain ⟨done, run, halt, out⟩ := SM.complete_run (k := k) h hg
  refine ⟨done, run, halt, out, ?_⟩
  rw [← eqInit]
  have small (u : ℕ) (hu : u ≤ 2*n) (z) (hz : Trace (TM.advance (SM.complete k g)) init u z)
      (j : Option I) : -(H : ℤ) - 1 ≤ (z.tape j).pos ∧ (z.tape j).pos ≤ (H : ℤ) + 1 := by
    obtain ⟨v, pre, _⟩ := trace_split sim hu
    have lift := SM.lift_many (k := k) pre blank
    have eq := trace_endpoint_unique hz lift
    subst z
    cases j with
    | none => change -(H : ℤ) - 1 ≤ 0 ∧ 0 ≤ (H : ℤ) + 1; omega
    | some j =>
      change -(H : ℤ) - 1 ≤ (v.tape j).pos ∧ (v.tape j).pos ≤ (H : ℤ) + 1
      have fence := stack_fence h tape rep j H (fun hle tr => height hle tr j) hu pre
      have pos : (tape j).pos = 0 := by by_cases hj : j = i <;> simp [tape, hj, blank, TM.Tape.loaded]
      dsimp only at fence
      rw [pos, zero_add] at fence
      have size := height (Nat.zero_le _) (.nil _) j
      omega
  have cap := height (Nat.le_refl _) h k
  intro u hu z hz j
  by_cases cut : u ≤ 2*n
  · have := small u cut z hz j
    omega
  · obtain ⟨v, pre, tail⟩ := trace_split hz (k := 2*n) (by omega)
    have := small _ le_rfl v pre j
    have := head_excursion tail j
    omega

/-- Release an actual stack computation, including the final output copy,
while bounding the distinct visited cells of its entire physical trace. -/
theorem complete_run_space {A Q I : Type} [DecidableEq I] [Fintype I]
    {n H : ℕ} {i k : I} {s : List A} {q} {g : SM.Rule A Q I} {x}
    (h : Trace (SM.advance g) (SM.origin q i s) n x) (hg : SM.advance g x = none)
    (height : ∀ {u z}, u ≤ n → Trace (SM.advance g) (SM.origin q i s) u z →
      ∀ j, (z.stack j).length ≤ H) :
    let load : Option I → TM.Tape (Option A) := fun j => if j = some i
      then TM.Tape.loaded none (s.map some) else TM.Tape.loaded none []
    let init : TM.Config _ _ _ := ⟨some (Sum.inl q), load⟩
    let time := 2 * n + 1 + (x.stack k).length
    ∃ done, Trace (TM.advance (SM.complete k g)) init time done ∧
      TM.advance (SM.complete k g) done = none ∧
      TM.whole none ((x.stack k).map some) (done.tape none) ∧
      VisitsAtMost (SM.complete k g) init time (Fintype.card (Option I) * (4 * H + 5)) := by
  obtain ⟨done, run, halt, out, fence⟩ := complete_run_fence (k := k) h hg height
  refine ⟨done, run, halt, out, ?_⟩
  have cover := visitsAtMost_of_common_fence _ _ fence
  convert cover using 2
  all_goals try with_reducible_and_instances rfl
  omega

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolSegments
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem Segment.trans {x y z : SM.Config A Q I} {t t' H : ℕ}
    (s : Segment m x t y H) (s' : Segment m y t' z H) : Segment m x (t+t') z H := by
  refine ⟨s.run.trans s'.run, fun {k u} hk h j => ?_⟩
  by_cases h₁ : k ≤ t
  · exact s.height h₁ h j
  · exact s'.height (show k-t ≤ t' by omega) (trace_drop s.run h (by omega)) j

/-- A sequence of calls with a common cost and space bound. -/
theorem segments_iterate {H B : ℕ} {state : ℕ → SM.Config A Q I} (n : ℕ)
    (start : ∀ j, ((state 0).stack j).length ≤ H)
    (step : ∀ i < n, ∃ t ≤ B, Segment m (state i) t (state (i+1)) H) :
    ∃ t ≤ n*B, Segment m (state 0) t (state n) H := by
  induction n with
  | zero =>
    refine ⟨0, by simp, (Segment.of_cost (Trace.nil _) start le_rfl).mono (by simp)⟩
  | succ n ih =>
    obtain ⟨t, ht, s⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨t', ht', s'⟩ := step n (by omega)
    exact ⟨t+t', by rw [Nat.succ_mul]; omega, s.trans s'⟩

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateBool _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

open _root_.OAI.Computability.IntegerMultiplication.Interface (go)
open _root_.OAI.Computability.IntegerMultiplication.Interface (outList)
open _root_.OAI.Computability.IntegerMultiplication.Interface (unload)

/-- P192's fixed program that encodes the delimited MSF pair as a tree. -/
noncomputable def loadCmd : Cmd := go

theorem unload_run (z : List Bool) (env : Env) :
    Prog.Run env unloadCmd (raw (send z).spell)
      (6 + 12 * z.length) (raw (z.map Ltr.bit)) := by
  rw [show 6 + 12 * z.length = 1 + (5 + 12 * z.length) by omega]
  exact Prog.Run.tie (unload z env)

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionBoundedMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

/-- Map into a reversed output forest. The cost of the parked accumulator
enters only the space bound, since the child command acts on the first
component of the pair. -/
theorem BoundedTask.map_reversed {I α β : Type*} [Inhabited α] [Codec α] [Codec β]
    (s : I → List α) (f : α → β) (V W : I → ℕ)
    (call : Task (fun u : (i : I) × Fin (s i).length => W u.1)
      (fun u => send ((s u.1)[u.2.val])) (fun u => send (f ((s u.1)[u.2.val]))))
    (hin : ∀ i, size (s i) ≤ V i) (hout : ∀ i, size ((s i).map f) ≤ V i)
    (hword : ∀ i x, x ∈ s i → size x ≤ W i) :
    BoundedTask (fun i => 2 * (s i).length * (W i + 1) + 1)
      (fun i => 2*(V i + W i + 1))
      (fun i => send ((s i), ([] : List β)))
      (fun i => send ((s i).map f).reverse) := by
  let d i := (s i).length
  let x i (j : ℕ) := (s i)[j]?.getD default
  let table i j := send (x i j)
  let a i j := (((s i).take j).map f).reverse
  let state i j := send (a i j)
  let X := (i : I) × Fin (d i)
  have xeq (v : X) : x v.1 v.2.val = (s v.1)[v.2.val] := by
    have hj : v.2.val < (s v.1).length := v.2.isLt
    simp [x, hj]
  have next (v : X) : state v.1 (v.2.val+1) = Tree.fork (send (f (x v.1 v.2.val)))
      (state v.1 v.2.val) := by
    simp only [state, a, List.take_succ_eq_append_getElem v.2.isLt, List.map_append,
      List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, send_cons, xeq]
  have loc := call.left (fun v : X => state v.1 v.2.val)
  have loc' : Task (fun v : X => W v.1)
      (fun v => Tree.fork (table v.1 v.2.val) (state v.1 v.2.val))
      (fun v => state v.1 (v.2.val+1)) := loc.conform (fun _ => rfl)
        (fun v => congrArg (fun z => Tree.fork (send z) _) (xeq v).symm)
        (fun v => by rw [next v, xeq v])
  have step := BoundedTask.of_time loc'
  let space i j := (Tree.fork (table i j) (state i j)).count + W i
  have tab_eq (i : I) : Task.forest (table i) (List.range (d i)) = send (s i) := by
    calc
      _ = send ((List.range (d i)).map (x i)) := by rw [← Task.forest_send, Task.forest_map]
      _ = _ := congrArg send (map_range_getD (s i))
  have hs (i : I) (j : ℕ) : (state i j).count ≤ V i := by
    change size (((s i).take j).map f).reverse ≤ _
    rw [size_reverse]
    exact (map_take_le (s i) f j).trans (hout i)
  have hword' (i : I) (j : ℕ) (hj : j < d i) : (table i j).count ≤ W i := by
    change size (x i j) ≤ _
    rw [xeq ⟨i,⟨j,hj⟩⟩]
    exact hword i _ (List.getElem_mem _)
  have run := BoundedTask.indexedPasses d table state (fun i _ => W i) space
    (fun i => 2*(V i + W i + 1)) step
    (fun i => by rw [tab_eq]; change size _ ≤ _; have := hin i; omega)
    (fun i j _ => by have := hs i j; omega)
    (fun i j hj => by
      have ht := hword' i j hj
      have hp := hs i j
      simp only [space, Tree.count]
      omega)
  have cost (i : I) :
      (∑ j ∈ Finset.range (d i), (W i + (table i j).count + 1)) + 1 ≤
        2 * (s i).length * (W i+1) + 1 := by
    have hh : ∑ j ∈ Finset.range (d i), (W i + (table i j).count + 1) ≤
        ∑ _j ∈ Finset.range (d i), (2*(W i+1)) :=
      Finset.sum_le_sum (fun j hj => by have := hword' i j (Finset.mem_range.mp hj); omega)
    simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, d] at hh
    rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hh
    exact Nat.add_le_add_right hh 1
  apply (run.mono cost (fun _ => le_rfl)).conform (fun _ => rfl) (fun _ => rfl)
  · intro i
    rw [tab_eq]
    rfl
  · intro i
    simp only [state, a, d, List.take_length]

/-- Map framed record calls over a stream in tape order. The answer has a
separate peak bound for resident input/output and the temporary storage of a
single invocation. Calls may have unbounded work as the word length grows. -/
theorem BoundedTask.mapping {I α β : Type*} [Inhabited α] [Codec α] [Codec β]
    (s : I → List α) (f : α → β) (V W : I → ℕ)
    (call : Task (fun u : (i : I) × Fin (s i).length => W u.1)
      (fun u => send ((s u.1)[u.2.val])) (fun u => send (f ((s u.1)[u.2.val]))))
    (hin : ∀ i, size (s i) ≤ V i) (hout : ∀ i, size ((s i).map f) ≤ V i)
    (hword : ∀ i x, x ∈ s i → size x ≤ W i) :
    BoundedTask (fun i => V i + (s i).length * (W i + 1))
      (fun i => V i + W i) (fun i => send (s i)) (fun i => send ((s i).map f)) := by
  have put : Easy (fun l : List α => (l, ([] : List β))) := Easy.identity.pair (Easy.const _)
  have start := BoundedTask.of_time (put.on s)
  have loop := BoundedTask.map_reversed s f V W call hin hout hword
  have finish := BoundedTask.of_time (Easy.reverse.on (fun i => ((s i).map f).reverse))
  have chain := (start.compose loop).compose finish
  apply (chain.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by change send ((s i).map f).reverse.reverse = send ((s i).map f); simp)).bound 3 3
  · intro i
    have h := hin i
    have g := hout i
    change size (s i) + (2*(s i).length*(W i+1)+1) + size ((s i).map f).reverse + 1 ≤ _
    rw [size_reverse, Nat.mul_assoc]
    omega
  · intro i
    have h := hin i
    have g := hout i
    change max (max (size (s i) + size (s i)) (2*(V i+W i+1)))
      (size ((s i).map f).reverse + size ((s i).map f).reverse) + 1 ≤ _
    rw [size_reverse]
    omega

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a pair of operand streams for the fixed-point product

A length scan supplies a unary repeat count. The machine copies the single
fractional-width ruler once per address and two linear zip passes align the
resulting records in the original address order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication.Code

variable {I A B : Type} [Codec A] [Codec B]

/-- Size of an address-ordered stream whose records are uniformly bounded. -/
theorem streamSize {A : Type} [Codec A] {n w : ℕ} (a : Fin n → A)
    (hw : ∀ j, size (a j) ≤ w) : size (List.ofFn a) ≤ (n + 1) * (w + 1) := by
  rw [← costSum_le_length_size]
  have h := costSum_le (t := size) (u := fun _ => w) (s := List.ofFn a) (by
    intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hw i)
  have heq : costSum (fun _ : A => w) (List.ofFn a) = n*w := by
    simp only [costSum, List.map_ofFn, Function.comp_def, List.ofFn_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  rw [heq] at h
  simp only [List.length_ofFn]
  nlinarith

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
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

namespace Programs

variable (p : Programs)

theorem compiled (c : Cmd) (hg : Prog.Good p.area [] c) (last : Bool)
    {r s t} (h : Prog.Run [] c r t s) :
    Trace (SM.advance p.rule) (wrap p last (Prog.machine p.area (entry p c hg) r [])) t
      (wrap p last (Prog.machine p.area none s [])) := by
  classical
  apply lift_run
  have hc := Prog.Run.compile_ok p.area h hg (fun i => by simp) []
  convert hc using 2
  all_goals try with_reducible_and_instances rfl
  change some _ = if h : ([],c) ∈ p.area then some _ else none
  rw [dite_eq_left (hg (Prog.sites_self _ _))]

theorem run_load {r s t} (h : Prog.Run [] p.load r t s) :
    Trace (SM.advance p.rule) (p.initial r) t (p.ready s) :=
  compiled p _ _ false h

theorem select {r : Reg Ltr} (last : Bool) (c : Cmd) (hg : Prog.Good p.area [] c)
    (marker : (r 0).head? = some Ltr.node)
    (choice : (r 0)[1]? = some (if last then Ltr.bit false else .node))
    (hc : c = if last then p.emit else p.step) :
    Trace (SM.advance p.rule) (p.ready r) 2
      (wrap p last (Prog.machine p.area (entry p c hg) r [])) := by
  classical
  refine Trace.cons (open_step p r) (Trace.single ?_)
  have e := restore p r marker
  have hh := top_open p r
  rw [choice] at hh
  cases last <;> subst c
  all_goals
    change (match SM.tops (opened p r) p.output with
      | some (.inl .node) => some _
      | some (.inl (.bit false)) => some _
      | _ => none).map _ = _
    rw [hh]
    change some (SM.Config.mk _ _) = some (SM.Config.mk _ _)
    rw [Option.some.injEq, SM.Config.mk.injEq]
    exact ⟨rfl,e⟩

theorem run_step {r s t} (marker : (r 0).head? = some Ltr.node) (tag : (r 0)[1]? = some .node)
    (h : Prog.Run [] p.step r t s) :
    Trace (SM.advance p.rule) (p.ready r) (2+t) (p.ready s) :=
  (select p false p.step (good_step p) marker tag rfl).trans (compiled p _ (good_step p) false h)

theorem run_emit {r s t} (marker : (r 0).head? = some Ltr.node) (tag : (r 0)[1]? = some (.bit false))
    (h : Prog.Run [] p.emit r t s) :
    Trace (SM.advance p.rule) (p.ready r) (2+t) (p.done s) :=
  (select p true p.emit (good_emit p) marker tag rfl).trans (compiled p _ (good_emit p) true h)

end Programs
end Schoolbook.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_UniformMultiplicationRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a space-bounded multiplication task to the manuscript's machine model

The input domain agrees definitionally with the earlier P192 multiplier's domain.
The same command loads all delimited inputs, executes the certified multiplication
task, decodes its result, and copies the raw product to a dedicated output tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication IntegerMultiplication.Code
open NearSquareRoot.Space

noncomputable abbrev MultiplicationInput :=
  {p : {v : Interface.Pair // v.1.length = v.2.length} // 1 ≤ p.val.1.length}

namespace MultiplicationInput

noncomputable abbrev operands (i : MultiplicationInput) : Interface.Pair := i.val.val
noncomputable abbrev width (i : MultiplicationInput) : ℕ := i.operands.1.length

end MultiplicationInput

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateFrame
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

/-- Compose two uniform commands while charging both clocks to one target
function and keeping one linear tape allowance. -/
theorem sequence {I : Type} {n t : I → ℕ} {a b c : I → Tree}
    (f : BoundedTask t n a b) (g : BoundedTask t n b c) : BoundedTask t n a c := by
  exact (f.compose g).bound 2 1 (fun i => by omega) (fun i => by simp)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonRegisters
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A shared physical tape index set for register-bounded programs

A finite candidate can have arbitrarily many control locations. The number of its
physical tape heads is bounded by the data-register names used in its syntax plus a
return-address tape and a separate output tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonRegisters

open IntegerMultiplication IntegerMultiplication.Prog
variable {A : Type}

theorem touched_lt {c : Prog A} {R : ℕ} (hR : 0 < R) (h : Within R c) :
    touched c < R := by
  cases c <;> simp_all [touched, Within]

theorem sites_within [Fintype A] {R : ℕ} (hR : 0 < R) (c : Prog A) (Γ : Scope A)
    (h : Within R c) : ∀ u ∈ sites Γ c, touched u.2 < R := by
  intro u hu
  induction c generalizing Γ with
  | pass | push | pop | again =>
    rw [sites.eq_def] at hu
    simp only [List.mem_singleton] at hu
    subst u
    exact touched_lt hR h
  | look i f ih =>
    rw [sites.eq_def] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hu
      exact ih x _ (h.2 x) hx
  | join p q hp hq =>
    rw [sites.eq_def] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hR
    · rcases List.mem_append.mp hu with hu | hu
      · exact hp _ h.1 hu
      · exact hq _ h.2 hu
  | tie p ih =>
    rw [sites.eq_def] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hR
    · exact ih _ h hu

theorem used_lt [Fintype A] {R : ℕ} (hR : 0 < R) {p : Prog A} (hp : Within R p)
    {i : ℕ} (hi : i ∈ used (sites [] p)) : i < R := by
  rcases List.mem_cons.mp hi with rfl | hi
  · exact hR
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
    exact sites_within hR p [] hp s hs

/-- Raw machine tapes are the bounded data registers, one return stack, and the output. -/
noncomputable def indexEmbedding [Fintype A] {R : ℕ} (hR : 0 < R) {p : Prog A} (hp : Within R p) :
    Option (Ix (sites [] p)) ↪ Option (Option (Fin R)) :=
  (Function.Embedding.optionMap (Function.Embedding.optionMap
    ⟨fun i => ⟨i.val, used_lt hR hp i.property⟩, fun _ _ e => Subtype.ext (congrArg Fin.val e)⟩))


end CommonRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product constructors for effective linear commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem effective_splitRoot {atom : Bool → P → Cmd} {node : P → Cmd} (i : ℕ)
    (ha : ∀ b, Effective ltr (atom b)) (hn : Effective ltr node) :
    Effective ltr (fun p => splitRoot i (fun b => atom b p) (node p)) := by
  apply effective_look ltr (Computable.const i)
  intro a
  apply Effective.join (effective_const ltr (.pop i))
  cases a with
  | none => exact effective_const ltr .pass
  | some c => cases c with
    | bit b => exact ha b
    | node => exact hn
    | _ => exact effective_const ltr .pass

noncomputable def leftCmd (c : Cmd) := splitRoot 0 (fun _ => .pass) (c.join (pack 0))

noncomputable def rightCmd (c : Cmd) := splitRoot 0 (fun _ => .pass)
  ((move 0 1 2).join (c.join ((move 1 0 2).join (pack 0))))

theorem effective_left {c : P → Cmd} (hc : Effective ltr c) :
    Effective ltr (fun p => leftCmd (c p)) :=
  effective_splitRoot _ (fun _ => effective_const _ _) (hc.join (effective_const _ _))

theorem effective_right {c : P → Cmd} (hc : Effective ltr c) :
    Effective ltr (fun p => rightCmd (c p)) :=
  effective_splitRoot _ (fun _ => effective_const _ _)
    ((effective_const _ _).join (hc.join (effective_const _ _)))

theorem within_left {c : Cmd} (hR : 1 ≤ R) (hc : Within R c) : Within R (leftCmd c) := by
  simp [leftCmd,RegisterWitness.splitRoot_within,Within,pack,hc]
  omega

theorem within_right {c : Cmd} (hR : 3 ≤ R) (hc : Within R c) : Within R (rightCmd c) := by
  simp [rightCmd,RegisterWitness.splitRoot_within,Within,move,forward,forwardBody,flood,give,pack,hc]
  omega

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-state selection on an absolute register bank

A parser may branch on an arbitrarily large finite state or fixed tree-depth
bound. Its only data operation uses the designated input register. A clock
majorant for its continuations can depend on the finite table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code CommonRegisters RegisterWitness Filter

theorem within_mono {A : Type} {R S : ℕ} (h : R ≤ S) (c : Prog A)
    (hc : Within R c) : Within S c := by
  induction c with
  | pass | again => trivial
  | push | pop => exact lt_of_lt_of_le hc h
  | look i branches ih => exact ⟨lt_of_lt_of_le hc.1 h, fun x => ih x (hc.2 x)⟩
  | join c d cIH dIH => exact ⟨cIH hc.1,dIH hc.2⟩
  | tie c ih => exact ih hc

/-- Finite command syntax over a finite alphabet mentions finitely many registers. -/
theorem within_eventually {A : Type} [Finite A] (c : Prog A) : ∀ᶠ R in atTop, Within R c := by
  classical
  induction c with
  | pass | again => exact Eventually.of_forall fun _ => trivial
  | push i a | pop i => exact eventually_gt_atTop i
  | look i f ih =>
    filter_upwards [eventually_gt_atTop i, Filter.eventually_all.mpr ih] with R h₁ h₂
    exact ⟨h₁,h₂⟩
  | join c d cIH dIH =>
    filter_upwards [cIH,dIH] with R hc hd
    exact ⟨hc,hd⟩
  | tie c ih => exact ih

end RegisterSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateEffectiveTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective families with simultaneous time and live-stack bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space Filter

/-- The bounded task contract for one specified command. -/
noncomputable def Runs {I : Type*} (c : Cmd) (t s : I → ℕ) (u v : I → Tree) : Prop :=
  ∃ C, ∀ i env r base, (∀ a, (letters r a).length ≤ base) →
    BoundedFits env c (pile 0 (u i) r) (pile 0 (v i) r)
      (C*(t i+1)) (base+C*(s i+1)) (C*(s i+1))

/-- The program file is computed from the outer parameter. Its register names
have a common bound even though its complexity constant may vary by parameter. -/
noncomputable def Family {P : Type} [Primcodable P] {I : P → Type}
    (t s : ∀ p, I p → ℕ) (u v : ∀ p, I p → Tree) : Prop :=
  ∃ (c : P → Cmd) (R : ℕ), Effective ltr c ∧ 0 < R ∧
    ∀ p, Within R (c p) ∧ Runs (c p) (t p) (s p) (u p) (v p)

namespace Runs

variable {I : Type} {c d : Cmd} {t s : I → ℕ} {u v w z : I → Tree}

theorem task (h : Runs c t s u v) : BoundedTask t s u v := ⟨c,h⟩

/-! The following restate the generic bounded-task constructions for the
specific commands that they build. -/

theorem explicit_compose {I : Type*} {c d : Cmd} {time space time' space' : I → ℕ}
    {input middle output : I → Tree}
    (h : Runs c time space input middle) (g : Runs d time' space' middle output) :
    Runs (c.join d) (fun i => time i + time' i) (fun i => max (space i) (space' i)) input output := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨D, hd⟩ := g
  refine ⟨C + D + 2, fun i env r base hr => ?_⟩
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

theorem explicit_bound {I : Type*} {c : Cmd} {time space time' space' : I → ℕ}
    {input output : I → Tree} (h : Runs c time space input output) (T S : ℕ)
    (ht : ∀ i, time i + 1 ≤ T * (time' i + 1))
    (hs : ∀ i, space i + 1 ≤ S * (space' i + 1)) :
    Runs c time' space' input output := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C * max T S, fun i env r base hr => ?_⟩
  have t := (Nat.mul_le_mul_left C (ht i)).trans (Nat.mul_le_mul_left C
    (Nat.mul_le_mul_right (time' i + 1) (le_max_left T S)))
  have s := (Nat.mul_le_mul_left C (hs i)).trans (Nat.mul_le_mul_left C
    (Nat.mul_le_mul_right (space' i + 1) (le_max_right T S)))
  rw [← Nat.mul_assoc] at t s
  exact (hc i env r base hr).mono t (Nat.add_le_add_left s _) s

theorem explicit_left {I : Type*} {cmd : Cmd} {time space : I → ℕ} {input output : I → Tree}
    (h : Runs cmd time space input output) (spectator : I → Tree) :
    Runs (KernelEffectiveFamily.leftCmd cmd) time (fun i => space i + (spectator i).count)
      (fun i => .fork (input i) (spectator i)) (fun i => .fork (output i) (spectator i)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+8, ?_⟩
  intro i env r base hr
  unfold KernelEffectiveFamily.leftCmd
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

theorem explicit_right {I : Type*} {cmd : Cmd} {time space : I → ℕ} {input output : I → Tree}
    (h : Runs cmd time space input output) (spectator : I → Tree) :
    Runs (KernelEffectiveFamily.rightCmd cmd) (fun i => (spectator i).count + time i) (fun i => space i + (spectator i).count)
      (fun i => .fork (spectator i) (input i)) (fun i => .fork (spectator i) (output i)) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C + 100, ?_⟩
  intro i env r base hr
  unfold KernelEffectiveFamily.rightCmd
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

theorem sequence (f : Runs c t s u v) (g : Runs d t s v w) : Runs (c.join d) t s u w :=
  explicit_bound (explicit_compose f g) 2 1 (fun i => by omega) (fun i => by simp)

theorem control {t s : I → ℕ} {u v : I → Tree} (tag : I → Bool)
    (hf : Runs c (fun i : {i // tag i = false} => t i.val) (fun i => s i.val)
      (fun i => u i.val) (fun i => v i.val))
    (ht : Runs d (fun i : {i // tag i = true} => t i.val) (fun i => s i.val)
      (fun i => u i.val) (fun i => v i.val)) :
    Runs (decodeBit c d) t (fun i => s i + (u i).count) (fun i => .fork (.atom (tag i)) (u i)) v :=
  by
  obtain ⟨C,hc⟩ := hf
  obtain ⟨D,hd⟩ := ht
  refine ⟨C+D+10,?_⟩
  intro i env r base hr
  let z := s i + (u i).count
  have cap : DeckCap (base + (C+D+10)*(z+1)) (pile 0 (.fork (.atom (tag i)) (u i)) r) := by
    apply (DeckCap.pile hr _ _).mono
    dsimp [Tree.count,z]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have inc (k : ℕ) (hk : k ≤ C+D) : k*(s i+1) ≤ (C+D+10)*(z+1) :=
    Nat.mul_le_mul (by omega) (by dsimp [z]; omega)
  have done (k : ℕ) (hk : k ≤ C+D) (cmd : Cmd)
      (run : BoundedFits env cmd (pile 0 (u i) r) (pile 0 (v i) r)
        (k*(t i+1)) (base+k*(s i+1)) (k*(s i+1)))
      (sel : (bif tag i then d else c) = cmd) :
      BoundedFits env (decodeBit c d) (pile 0 (.fork (.atom (tag i)) (u i)) r)
        (pile 0 (v i) r) ((C+D+10)*(t i+1))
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

theorem bound {t' s' : I → ℕ} (h : Runs c t s u v) (T S : ℕ)
    (ht : ∀ i, t i+1 ≤ T*(t' i+1)) (hs : ∀ i, s i+1 ≤ S*(s' i+1)) :
    Runs c t' s' u v :=
  explicit_bound h T S ht hs

theorem on {J : Type*} (h : Runs c t s u v) (f : J → I) :
    Runs c (t ∘ f) (s ∘ f) (u ∘ f) (v ∘ f) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun j => h (f j)⟩

theorem mono {t' s' : I → ℕ} (h : Runs c t s u v)
    (ht : ∀ i, t i ≤ t' i) (hs : ∀ i, s i ≤ s' i) : Runs c t' s' u v :=
  h.bound 1 1 (fun i => by simpa using ht i) (fun i => by simpa using hs i)

theorem of_time (h : ∃ C, ∀ x env, Fits.value env c 0 (u x) (v x) (C*(t x+1))) :
    Runs c t (fun i => (u i).count+t i) u v :=
  by
  obtain ⟨C, hc⟩ := h
  refine ⟨C + 1, fun i env r base hr => ?_⟩
  have space : C * (t i + 1) + (u i).count ≤ (C + 1) * ((u i).count + t i + 1) := by
    simp only [Nat.succ_mul, Nat.mul_add, Nat.mul_one]
    omega
  have g := BoundedFits.of_fits (hc i env r)
    (cap := base + ((C + 1) * ((u i).count + t i + 1))) (depth := (C + 1) * ((u i).count + t i + 1))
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

end Runs

namespace Family

variable {P : Type} [Primcodable P] {I J : P → Type} {t s : ∀ p, I p → ℕ}
  {u v w z : ∀ p, I p → Tree}

theorem fixed_run (c : Cmd) (h : ∀ p, Runs c (t p) (s p) (u p) (v p)) : Family t s u v := by
  obtain ⟨R,hR,hr⟩ : ∃ R, 0 < R ∧ Within R c :=
    ((eventually_gt_atTop (0:ℕ)).and (RegisterSelect.within_eventually c)).exists
  exact ⟨fun _ => c,R,effective_const _ _,hR,fun p => ⟨hr,h p⟩⟩

/-- A single task on all indices and inputs supplies a constant emitter. -/
theorem joint (h : BoundedTask (fun x : Sigma I => t x.1 x.2) (fun x => s x.1 x.2)
    (fun x => u x.1 x.2) (fun x => v x.1 x.2)) : Family t s u v := by
  obtain ⟨c,C,hc⟩ := h
  exact fixed_run c fun p => ⟨C,fun i => hc ⟨p,i⟩⟩

theorem on (h : Family t s u v) (f : ∀ p, J p → I p) :
    Family (fun p => t p ∘ f p) (fun p => s p ∘ f p)
      (fun p => u p ∘ f p) (fun p => v p ∘ f p) := by
  obtain ⟨c,R,he,hR,hc⟩ := h
  exact ⟨c,R,he,hR,fun p => ⟨(hc p).1,(hc p).2.on (f p)⟩⟩

theorem conform {t' s' : ∀ p, I p → ℕ} {u' v' : ∀ p, I p → Tree} (h : Family t s u v)
    (ht : ∀ p i, t p i = t' p i) (hs : ∀ p i, s p i = s' p i)
    (hu : ∀ p i, u p i = u' p i) (hv : ∀ p i, v p i = v' p i) : Family t' s' u' v' :=
  (funext (fun p => funext (ht p))) ▸ (funext (fun p => funext (hs p))) ▸
    (funext (fun p => funext (hu p))) ▸ (funext (fun p => funext (hv p))) ▸ h

theorem mono {t' s' : ∀ p, I p → ℕ} (h : Family t s u v)
    (ht : ∀ p i, t p i ≤ t' p i) (hs : ∀ p i, s p i ≤ s' p i) : Family t' s' u v := by
  obtain ⟨c,R,he,hR,hc⟩ := h
  exact ⟨c,R,he,hR,fun p => ⟨(hc p).1,(hc p).2.mono (ht p) (hs p)⟩⟩

theorem sequence (f : Family t s u v) (g : Family t s v w) : Family t s u w := by
  obtain ⟨c,R,ce,hR,hc⟩ := f
  obtain ⟨d,S,de,_,hd⟩ := g
  exact ⟨fun p => (c p).join (d p),max R S,ce.join de,hR.trans_le (le_max_left ..),
    fun p => ⟨⟨RegisterSelect.within_mono (le_max_left ..) _ (hc p).1,
      RegisterSelect.within_mono (le_max_right ..) _ (hd p).1⟩,(hc p).2.sequence (hd p).2⟩⟩

end Family
end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveTask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective command families with an input-dependent clock

The type of inputs may vary with the generated command, for example with
the arity of a binary table. Its numeric command file is computed from the
outer parameter alone. Runtime promises may refer to mathematical input
data that are absent from the tape encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveTask
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

noncomputable def Runs {X : Type*} (c : Cmd) (a : X → ℕ) (src dst : X → Tree) : Prop :=
  ∃ C : ℕ, ∀ x env, Fits.value env c 0 (src x) (dst x) (C*(a x+1))

noncomputable def Family {P : Type} [Primcodable P] (R : ℕ) {X : P → Type}
    (a : ∀ p, X p → ℕ) (src dst : ∀ p, X p → Tree) : Prop :=
  ∃ c : P → Cmd, Effective ltr c ∧
    ∀ p, Within R (c p) ∧ Runs (c p) (a p) (src p) (dst p)

namespace Runs
variable {X Y : Type*} {c d : Cmd} {a b : X → ℕ} {u v w : X → Tree}

theorem on (h : Runs c a u v) (f : Y → X) : Runs c (a ∘ f) (u ∘ f) (v ∘ f) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun x => h (f x)⟩

theorem conform (h : Runs c a u v) {b : X → ℕ} {p q : X → Tree}
    (cost : ∀ x, a x=b x) (src : ∀ x, u x=p x) (dst : ∀ x, v x=q x) : Runs c b p q := by
  rwa [←funext cost,←funext src,←funext dst]

theorem bound (h : Runs c a u v) (K : ℕ) (hk : ∀ x, a x+1 ≤ K*(b x+1)) : Runs c b u v := by
  obtain ⟨C,h⟩ := h
  exact ⟨C*K,fun x env r => (h x env r).mono (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C (hk x))⟩

theorem comp (h : Runs c a u v) (g : Runs d b v w) : Runs (c.join d) (fun x => a x+b x) u w := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D+2,fun x env r => ((h x env r).join (g x env r)).mono ?_⟩
  dsimp only
  have hc := Nat.mul_le_mul_left C (show a x+1≤a x+b x+1 by omega)
  have hd := Nat.mul_le_mul_left D (show b x+1≤a x+b x+1 by omega)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end Runs

end EffectiveTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_NamedPackedRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed computation bounds for a specified physical command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedPacked

open IntegerMultiplication Code Strip

variable {X Y : Type} {c d : Cmd} {a b : X → ℝ} {u v w : X → Tree}

/-- The real-valued P192 run and packet bounds with the executable kept fixed. -/
structure CarriesAt (c : Cmd) (a : X → ℝ) (p q : X → Tree) : Prop where
  budget : ∀ x, 1 ≤ a x
  work : ∃ t : X → ℕ, EffectiveTask.Runs c t p q ∧ ∃ C : ℕ, ∀ x, (t x:ℝ)+1 ≤ C*a x
  small : Volume a p

namespace CarriesAt

theorem forget (h : CarriesAt c a u v) : Carries a u v := by
  obtain ⟨t,r,C,b⟩ := h.work
  exact ⟨⟨h.budget,t,⟨c,r⟩,C,b⟩,h.small⟩

theorem exists_of_carries (h : Carries a u v) : ∃ c : Cmd, CarriesAt c a u v := by
  obtain ⟨pos,t,⟨c,run⟩,C,b⟩ := h.runs
  exact ⟨c,pos,⟨t,run,C,b⟩,h.small⟩

theorem on (h : CarriesAt c a u v) (f : Y → X) : CarriesAt c (a ∘ f) (u ∘ f) (v ∘ f) := by
  obtain ⟨t,r,C,b⟩ := h.work
  exact ⟨fun y => h.budget _,⟨t ∘ f,r.on f,C,fun y => b _⟩,h.small.along f⟩

theorem larger (h : CarriesAt c a u v) (e : ∀ x,a x ≤ b x) : CarriesAt c b u v := by
  obtain ⟨t,r,C,gt⟩ := h.work
  exact ⟨fun x => (h.budget x).trans (e x),⟨t,r,C,fun x => (gt x).trans (by gcongr; exact e x)⟩,
    (h.forget.larger e).small⟩

theorem next (h : CarriesAt c a u v) (g : CarriesAt d a v w) : CarriesAt (c.join d) a u w := by
  obtain ⟨t,r,C,b⟩ := h.work
  obtain ⟨s,f,D,e⟩ := g.work
  exact ⟨h.budget,⟨fun x => t x+s x,r.comp f,C+D,fun x => by push_cast <;> linarith [b x,e x]⟩,h.small⟩

/-- A natural tape clock which dominates the real allowance works for this very command. -/
theorem bounds (h : CarriesAt c a u v) (t : X → ℕ) (le : ∀x,a x ≤ t x) :
    EffectiveTask.Runs c t u v := by
  obtain ⟨s,r,C,b⟩ := h.work
  apply r.bound (C+1)
  intro x
  have hj : (s x:ℝ)+1 ≤ (C:ℝ)*t x := (b x).trans (mul_le_mul_of_nonneg_left (le x) (Nat.cast_nonneg _))
  have h' : s x+1 ≤ C*t x := by exact_mod_cast hj
  rw [Nat.succ_mul,Nat.mul_succ]; omega

theorem release (h : CarriesAt c a u v) : EffectiveTask.Runs c (fun x => ⌈a x⌉₊) u v :=
  h.bounds _ (fun _ => Nat.le_ceil _)

end CarriesAt

/-- The exponent for polynomial descriptor work may depend on the command,
while its syntax is already fixed. -/
noncomputable def BreezeAt (c : Cmd) (f : X → ℝ) (r : Regime X) (n l : X → ℕ) (p q : X → Tree) : Prop :=
  (∀ x,1 ≤ f x) ∧ ∃ d,CarriesAt c (runrate f r n l d) p q

namespace BreezeAt

variable {f g : X → ℝ} {r : Regime X} {n l : X → ℕ}

theorem exists_of_breeze (h : Breeze f r n l u v) : ∃ c : Cmd, BreezeAt c f r n l u v := by
  obtain ⟨pos,D,H⟩ := h
  obtain ⟨c,go⟩ := CarriesAt.exists_of_carries H
  exact ⟨c,pos,D,go⟩

theorem on (h : BreezeAt c f r n l u v) (j : Y → X) :
    BreezeAt c (f ∘ j) (r.pull j) (n ∘ j) (l ∘ j) (u ∘ j) (v ∘ j) := by
  obtain ⟨pos,d,h⟩ := h
  exact ⟨fun y => pos (j y),d,h.on j⟩

theorem raise (h : BreezeAt c f r n l u v) (le : ∀ x, f x ≤ g x) : BreezeAt c g r n l u v := by
  obtain ⟨pos,D,h⟩ := h
  exact ⟨fun x => (pos x).trans (le x),D,h.larger fun x =>
    mul_le_mul_of_nonneg_left (le x) (by unfold mass; positivity)⟩

end BreezeAt
end NamedPacked

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedBranch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed binary decoder for named packed commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NamedPacked Space CommonRegisters GeneratorSyntax

noncomputable def branchCmd (pre left right : Cmd) := pre.join (decodeBit left right)

theorem effective_branchCmd {P : Type} [Primcodable P] {left right : P → Cmd}
    (pre : Cmd) (hl : Effective ltr left) (hr : Effective ltr right) :
    Effective ltr (fun p => branchCmd pre (left p) (right p)) := by
  apply (effective_const ltr pre).join
  apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
  apply KernelEffectiveFamily.effective_splitRoot _ _ (effective_const _ _)
  intro b; cases b <;> assumption

theorem within_branchCmd {pre left right : Cmd} {R : ℕ} (hR : 0 < R)
    (hp : Within R pre) (hl : Within R left) (hr : Within R right) :
    Within R (branchCmd pre left right) := by
  refine ⟨hp,RegisterWitness.splitRoot_within.mpr ⟨hR,trivial,trivial,?_⟩⟩
  exact RegisterWitness.splitRoot_within.mpr ⟨hR,hl,hr,trivial⟩

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed strip programs with a rectangular interchange parameter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedPacked
open IntegerMultiplication Code Strip KernelEffectiveFamily

theorem CarriesAt.right {X : Type} {a : X → ℝ} {u v h : X → Tree} {c : Cmd}
    (r : CarriesAt c a u v) (park : Volume a h) :
    CarriesAt (rightCmd c) a (together h u) (together h v) := by
  obtain ⟨t,run,C,cost⟩ := r.work
  obtain ⟨D,hd⟩ := park
  refine ⟨r.budget,⟨fun x => (h x).count + t x,?_,D+C,fun x => ?_⟩,
    (Volume.fork ⟨D,hd⟩ r.small r.budget)⟩
  · exact (
      Exists.intro (91 + Classical.choose run) fun (x : X) (env : Env) (r : Deck) =>
        have h₁ := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) (h x) env (pile 0 (u x) r);
        have h₂ := Classical.choose_spec run x env (pile 1 (h x) r);
        have h₃ := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (h x) env (pile 0 (v x) r);
        have h₄ := fits_pack (h x) (v x) r 0 env;
        Fits.mono
          (fits_pair
            (Fits.join
              (Eq.mp
                (congrArg (fun (_a : Deck) => Fits env (move 0 1 2) (pile 0 (h x) (pile 0 (u x) r)) _a (42 * (h x).count))
                  (pile_comm 1 (h x) r 0 (u x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                h₁)
              (Fits.join h₂
                (Fits.join
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => Fits env (move 1 0 2) _a (pile 0 (h x) (pile 0 (v x) r)) (42 * (h x).count))
                      (pile_comm 1 (h x) r 0 (v x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    h₃)
                  h₄))))
          (have H := (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 11 ≤ 91);
          Eq.mpr
            (id
              (congr
                (congrArg LE.le
                  (congrFun'
                    (congrArg HAdd.hAdd
                      (congrFun'
                        (congrArg HAdd.hAdd
                          (congrArg (HAdd.hAdd (42 * (h x).count))
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrFun'
                                  (congrArg HAdd.hAdd
                                    (Eq.trans (Nat.mul_add (Classical.choose run) (t x) 1)
                                      (congrArg (HAdd.hAdd (Classical.choose run * t x))
                                        (Nat.mul_one (Classical.choose run)))))
                                  (42 * (h x).count + 1 + 2)))
                              2)))
                        2))
                    4))
                (Eq.trans (Nat.mul_add (91 + Classical.choose run) ((h x).count + t x) 1)
                  (congr
                    (congrArg HAdd.hAdd
                      (Eq.trans (Nat.mul_add (91 + Classical.choose run) (h x).count (t x))
                        (congr (congrArg HAdd.hAdd (Nat.add_mul 91 (Classical.choose run) (h x).count))
                          (Nat.add_mul 91 (Classical.choose run) (t x)))))
                    (Nat.mul_one (91 + Classical.choose run))))))
            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (h x).count + (Classical.choose run * t x + Classical.choose run + (42 * (h x).count + 1 + 2) + 2) + 2 + 4 ≤ 91 * (h x).count + Classical.choose run * (h x).count + (91 * t x + Classical.choose run * t x) + (91 + Classical.choose run)))))
  · push_cast
    linarith [hd x,cost x]

end NamedPacked

namespace Controlled.Effective

open IntegerMultiplication Code Strip KernelEffectiveFamily NamedPacked CommonRegisters GeneratorSyntax Filter

/-- A command constructor with a computable emitter and a common register limit
on every register-bounded family of children. -/
structure Frame where
  apply : Cmd → Cmd
  effective : ∀ {P : Type} [Primcodable P] {child : P → Cmd}, GeneratorSyntax.Effective ltr child →
    GeneratorSyntax.Effective ltr (fun p => apply (child p))
  within : ∀ R, ∃ B, 0 < B ∧ ∀ child, Within R child → Within B (apply child)

/-- A fixed finite instruction context. The rectangular command is its only
replaceable leaf. Its subcalls never install a new recursive binder. -/
inductive Template where
  | rectangle
  | fixed (cmd : Cmd)
  | next (a b : Template)
  | right (a : Template)
  | branch (pre : Cmd) (a b : Template)
  | frame (f : Frame) (a : Template)

noncomputable def Template.eval : Template → Cmd → Cmd
  | .rectangle, c => c
  | .fixed f, _ => f
  | .next a b, c => (a.eval c).join (b.eval c)
  | .right a, c => rightCmd (a.eval c)
  | .branch pre a b, c => PositionProgram.branchCmd pre (a.eval c) (b.eval c)
  | .frame f a, c => f.apply (a.eval c)

theorem Template.effective (t : Template) {P : Type} [Primcodable P] {child : P → Cmd}
    (hc : GeneratorSyntax.Effective ltr child) :
    GeneratorSyntax.Effective ltr (fun p => t.eval (child p)) := by
  induction t with
  | rectangle => exact hc
  | fixed c => exact effective_const _ _
  | next a b ha hb => exact ha.join hb
  | right a ha => exact effective_right ha
  | branch pre a b ha hb => exact PositionProgram.effective_branchCmd pre ha hb
  | frame f a ha => exact f.effective ha

theorem Template.within (t : Template) (R : ℕ) :
    ∃ B, 0 < B ∧ ∀ c, Within R c → Within B (t.eval c) := by
  induction t with
  | rectangle =>
    exact ⟨R+1,by omega,fun c hc => RegisterSelect.within_mono (by omega) c hc⟩
  | fixed cmd =>
    obtain ⟨B,pos,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (RegisterSelect.within_eventually cmd)).exists
    exact ⟨B,pos,fun _ _ => h⟩
  | next a b ha hb =>
    obtain ⟨A,hA,ca⟩ := ha
    obtain ⟨B,_,cb⟩ := hb
    exact ⟨max A B,hA.trans_le (le_max_left ..),fun c h => ⟨
      RegisterSelect.within_mono (le_max_left ..) _ (ca c h),
      RegisterSelect.within_mono (le_max_right ..) _ (cb c h)⟩⟩
  | right a ha =>
    obtain ⟨A,_,ca⟩ := ha
    exact ⟨max 3 A,by omega,fun c h =>
      within_right (le_max_left ..) (RegisterSelect.within_mono (le_max_right ..) _ (ca c h))⟩

  | branch pre a b ha hb =>
    obtain ⟨A,pa,ca⟩ := ha
    obtain ⟨B,_,cb⟩ := hb
    obtain ⟨E,preCap⟩ := (RegisterSelect.within_eventually pre).exists
    let M := max (max A B) E
    have aM : A ≤ M := (le_max_left ..).trans (le_max_left ..)
    have bM : B ≤ M := (le_max_right ..).trans (le_max_left ..)
    exact ⟨M,pa.trans_le aM,fun c hc => PositionProgram.within_branchCmd (pa.trans_le aM)
      (RegisterSelect.within_mono (le_max_right ..) _ preCap)
      (RegisterSelect.within_mono aM _ (ca c hc)) (RegisterSelect.within_mono bM _ (cb c hc))⟩
  | frame f a ha =>
    obtain ⟨A,_,ca⟩ := ha
    obtain ⟨B,pb,cb⟩ := f.within A
    exact ⟨B,pb,fun c hc => cb _ (ca _ hc)⟩

/-- One command template for all interchange files and exponents fulfilling
`rect`, across the entire input domain `X`. -/
noncomputable def Program {X : Type} (rect : Cmd → ℝ → Prop) (width : X → ℕ) (r : Regime X) (n l : X → ℕ)
    (u v : X → Tree) : Prop :=
  ∃ t : Template, ∀ c ρ, 0 ≤ ρ → rect c ρ →
    BreezeAt (t.eval c) (Spindle.modes width (τ := ρ)) r n l u v

namespace Program
variable {X : Type} {rect : Cmd → ℝ → Prop} {width n l : X → ℕ} {r : Regime X} {u v w : X → Tree}

/-- A single zero-exponent computation can be hardwired for all exponents. -/
theorem fixed (h : Breeze (Spindle.modes width (τ := 0)) r n l u v) : Program rect width r n l u v := by
  obtain ⟨c,run⟩ := BreezeAt.exists_of_breeze h
  refine ⟨.fixed c,fun _ _ hr _ => run.raise fun x => ?_⟩
  simpa only [Spindle.modes,Real.rpow_zero] using (Spindle.belly width hr x)

end Program
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryInterface
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

open IntegerMultiplication Code Strip Strip.Dims Loom Adic

noncomputable abbrev Header := Tally × List Tally × List Tally × List Tally

noncomputable def header (n : ℕ) (P G B : Tape) : Tree := send ((tally n,shape P,shape G,shape B) : Header)

end InterchangeROMBinary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectPrep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed rectangle-header prelude_ for arbitrary data streams

Only the represented geometry determines the prelude_. The record family, its
width bound, and the physical interchange implementation are supplied later.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedPacked

open IntegerMultiplication Code Strip KernelEffectiveFamily

theorem CarriesAt.left {X : Type} {a : X → ℝ} {u v h : X → Tree} {c : Cmd}
    (run : CarriesAt c a u v) (park : Volume a h) :
    CarriesAt (leftCmd c) a (together u h) (together v h) := by
  obtain ⟨t,r,C,b⟩ := run.work
  exact ⟨run.budget,⟨t,(
      Exists.intro (Classical.choose r + 7) fun (x : X) (env : Env) (r_1 : Deck) =>
        Fits.mono (fits_pair (Fits.join (Classical.choose_spec r x env (pile 0 (h x) r_1)) (fits_pack (v x) (h x) r_1 0 env)))
          (Eq.mpr
            (id
              (congrArg (fun (_a : ℕ) => Classical.choose r * (t x + 1) + 1 + 2 + 4 ≤ _a)
                (Nat.add_mul (Classical.choose r) 7 (t x + 1))))
            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose r * (t x + 1) + 1 + 2 + 4 ≤ Classical.choose r * (t x + 1) + 7 * (t x + 1))))),C,b⟩,
    Volume.fork run.small park run.budget⟩

end NamedPacked

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectRate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-! # Time and packed mass of the physical binary rectangle -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication Code Strip Strip.Dims Loom Adic NamedPacked InterchangeROMBinary

theorem charge_bound {X : Type} {r : Regime X} {N w l : X → ℕ} {a : X → Tree}
    (small : r.Small a) (len : ∀ x, w x ≤ l x) (D : ℕ) :
    ∃ d K : ℕ, ∀ x, (charge (N x) (w x) (a x).count D : ℝ) ≤ K * mass r N l d x := by
  obtain ⟨d,C,bound⟩ := ((small.extent.add (Dom.const r.scale 1)).pow D)
  refine ⟨d,C+1,fun x => ?_⟩
  have h : ((a x).count+1)^D ≤ C*(r.scale x+1)^d := bound x
  have le : w x + ((a x).count+1)^D ≤ (C+1)*(l x + (r.scale x+1)^d) := by
    specialize len x
    rw [Nat.succ_mul, Nat.mul_add]
    omega
  have final := Nat.mul_le_mul_left (N x) le
  rw [← Nat.mul_assoc,Nat.mul_comm (N x) (C+1),Nat.mul_assoc] at final
  unfold InterchangeROMBinary.charge mass
  exact_mod_cast final

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRowControls
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source controls in rows with a fixed high prefix

Each row header contains the global header and the little-endian bits of the
fixed prefix. Within a row, selectors read the complete original source word,
including both the active low prefix and the fixed high prefix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Loom

noncomputable section

variable {X : Type} {r : Regime X}

/-- Pack a fixed high row address together with its complete low word. -/
noncomputable def prefixRowJoin (A p n g s : ℕ) :
    Adopt ((line 2 A).cart (line 2 (p+n+g+n+s))) (line 2 (A+p+n+g+n+s)) :=
  (tile 2 A (p+n+g+n+s)).thenDo (castN 2 _ _ (by omega))

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveHighRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named prepared switch mask below a fixed high prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective
open IntegerMultiplication Code Strip Strip.Dims Loom Adic Packed
noncomputable section

theorem tileEmpty {A : ℕ} (a : Block 2 A) (v : Block 2 0) :
    (tile 2 A 0).cast (a,v) = a := by
  apply Adic.distinct
  rw [tile_most]
  have hv : (most v).length = 0 := by simp
  simp [List.length_eq_zero_iff.mp hv]

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatGateKey
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical dimension markers for a two-position gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits NearSquareRoot.Space

/-- Convert ordered little-endian positions into the three inactive ranges of
a flat gate, listed from the most significant end. -/
noncomputable def flatGatePositionWidths (u : Tally × Tally × Tally) : Tally × Tally × Tally :=
  ((cutLists (() :: u.2.1, u.1)).2, (cutLists (() :: u.2.2, u.2.1)).2, u.2.2)

theorem flatGatePositionWidths_easy : Easy flatGatePositionWidths := by
  unfold flatGatePositionWidths
  exact ((easy_cut (show Easy (fun u : Tally × Tally × Tally => (() :: u.2.1, u.1)) by
    fun_prop)).sndCompose).pair (((easy_cut (show Easy (fun u : Tally × Tally × Tally =>
      (() :: u.2.2, u.2.1)) by fun_prop)).sndCompose).pair Easy.snd.sndCompose)

theorem flatGatePositionWidths_values (k hi lo : ℕ) :
    flatGatePositionWidths (tally k, tally hi, tally lo) =
      (tally (k-hi-1),tally (hi-lo-1),tally lo) := by
  simp [flatGatePositionWidths,cutLists,tally,Nat.sub_sub]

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
open IntegerMultiplication.Loom NearSquareRoot.Space

noncomputable section

noncomputable def gateResize {k : ℕ} (hi lo : Fin k) (h : lo < hi) :=
  castN 2 _ k (gateWidth hi lo h)

theorem least_resize {k : ℕ} (hi lo : Fin k) (h : lo < hi) (y) :
    least ((gateResize hi lo h).cast y) = least y :=
  congrArg List.reverse (castN_most y (gateWidth hi lo h))

/-- The finite four-way maps are static. Their two selected positions come from
the dynamic input header. -/
noncomputable def digitGate (φ : Bool × Bool → Bool × Bool) (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  let r := φ (title x.1,title x.2)
  (maskDigit r.1,maskDigit r.2)

theorem title_mask (x : Bool) : title (maskDigit x) = x := by
  cases x <;> decide

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwapKey
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Materializing the headers of a flat swap program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space

/-- Shared register width together with the two positions of each move. -/
noncomputable def flatSwapInput (k : ℕ) (moves : List (Fin k × Fin k)) : Tally × List (Tally × Tally) :=
  (tally k, moves.map (fun z => (tally z.1.val, tally z.2.val)))

/-- Each gate receives the register width and its ordered little-endian positions. -/
noncomputable def flatSwapKeys (k : ℕ) (moves : List (Fin k × Fin k)) : List (Tally × Tally × Tally) :=
  moves.map fun z => (tally k,tally (max z.1.val z.2.val),tally (min z.1.val z.2.val))

noncomputable def orderedKey (q : Tally × Tally × Tally) : Tally × Tally × Tally :=
  let clipped := cutLists q.2
  (q.1, q.2.1 ++ clipped.2, clipped.1)

theorem orderedKey_easy : Easy orderedKey := by
  have h := easy_cut (show Easy (fun q : Tally × Tally × Tally => q.2) from Easy.snd)
  exact Easy.fst.pair ((((show Easy (fun q : Tally × Tally × Tally => q.2.1) by fun_prop).pair
    h.sndCompose).compose Easy.append).pair h.fstCompose)

theorem orderedKey_values (k a b : ℕ) :
    orderedKey (tally k,tally a,tally b) = (tally k,tally (max a b),tally (min a b)) := by
  simp only [orderedKey,cutLists,tally_length]
  simp only [tally,List.take_replicate,List.drop_replicate,← List.replicate_add]
  rw [show a + (b - a) = max a b by omega]

noncomputable def buildSwapKeys (backwards : Bool) (q : Tally × List (Tally × Tally)) :=
  let keys := polyPush orderedKey q
  if backwards then keys.reverse else keys

theorem buildSwapKeys_poly (backwards : Bool) : Poly (buildSwapKeys backwards) := by
  have f := Poly.push ([] : Tally) (([],[]) : Tally × Tally) orderedKey_easy.poly
  cases backwards
  · exact f
  · exact f.rev

theorem buildSwapKeys_values (backwards : Bool) (k : ℕ) (s : List (Fin k × Fin k)) :
    buildSwapKeys backwards (flatSwapInput k s) = flatSwapKeys k (if backwards then s.reverse else s) := by
  cases backwards <;> simp [buildSwapKeys,flatSwapInput,flatSwapKeys,polyPush,List.map_map,
    Function.comp_def,orderedKey_values,List.map_reverse]

theorem flatSwapKeys_size (k : ℕ) (s : List (Fin k × Fin k)) :
    size (flatSwapKeys k s) ≤ (6*k+6)*s.length + 1 := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    simp only [flatSwapKeys,List.map_cons,size_cons,size_prod,size_tally,tally_length,
      List.length_cons,Nat.mul_succ]
    have hmax := max_le z.1.isLt.le z.2.isLt.le
    have hmin := (min_le_left z.1.val z.2.val).trans z.1.isLt.le
    change size (s.map _) ≤ _ at ih
    omega

theorem flatSwapInput_size (k : ℕ) (s : List (Fin k × Fin k)) :
    size (flatSwapInput k s) ≤ (4*k+4)*s.length + 2*k+3 := by
  have cap (l : List (Fin k × Fin k)) :
      size (l.map fun z => (tally z.1.val,tally z.2.val)) ≤ (4*k+4)*l.length+1 := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      simp only [List.map_cons,size_cons,size_prod,size_tally,tally_length,List.length_cons,Nat.mul_succ]
      have := z.1.isLt
      have := z.2.isLt
      omega
  simp only [flatSwapInput,size_prod,size_tally,tally_length]
  have := cap s
  omega

/-- All headers, including their list cells, fit a uniform multiple of the
record count whenever the number of transpositions is linear in the bit count. -/
theorem flatSwapKeys_cap (D : ℕ) : ∃ C : ℕ, ∀ (k : ℕ) (moves : List (Fin k × Fin k)),
    moves.length ≤ D*(k+1) → (send (flatSwapKeys k moves)).count ≤ C * 2^k := by
  obtain ⟨A,hA⟩ := polynomial_le_multiple_array_length 2
  refine ⟨(6*D+1)*A, fun k moves h => ?_⟩
  change size (flatSwapKeys k moves) ≤ _
  refine (flatSwapKeys_size k moves).trans ?_
  calc
    _ ≤ (6*k+6)*(D*(k+1))+1 := by gcongr
    _ ≤ (6*D+1)*(k+1)^2 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le k]
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hA k)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sequential address transpositions on a flat record stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Packed
open IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable section

/-- Moving complete records by an address permutation preserves the encoded tree
size, even when records have different sizes. -/
theorem stripe_count_perm {A : Type} (s : Series A) (e : Equiv.Perm A) (f : A → Tree) :
    (stripe s (f ∘ e)).count = (stripe s f).count := by
  have h : (s.explore.map e).Perm s.explore :=
    List.perm_ext_iff_of_nodup (s.nodup.map e.injective) s.nodup |>.mpr (fun x =>
      ⟨fun _ => s.complete x, fun _ => List.mem_map.mpr ⟨e.symm x,s.complete _,e.apply_symm_apply x⟩⟩)
  rw [stripe_simple,stripe_simple,Task.forest_count,Task.forest_count]
  simp only [costSum]
  have hs := (h.map (fun x => (f x).count)).sum_eq
  rw [List.map_map] at hs
  exact congrArg (fun x => s.explore.length + x + 1) hs

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwapSchedule
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded linear-space iteration of supplied two-position exchanges -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Code NearSquareRoot.Space

noncomputable section

noncomputable def swapDescriptor (k : ℕ) (a : Fin k × Fin k) :=
  (tally k, tally (max a.1 a.2).val, tally (min a.1 a.2).val)

noncomputable def descriptorAt (k : ℕ) (moves : List (Fin k × Fin k)) (j : ℕ) :=
  ((moves.map (swapDescriptor k))[j]?).getD ([],[],[])

theorem descriptor_exact {k : ℕ} (moves : List (Fin k × Fin k)) (j : Fin moves.length) :
    descriptorAt k moves j.val = swapDescriptor k moves[j.val] := by
  simp [descriptorAt,j.isLt]

theorem descriptor_forest {k : ℕ} (moves : List (Fin k × Fin k)) :
    Task.forest (fun j => send (descriptorAt k moves j)) (List.range moves.length) =
      send (moves.map (swapDescriptor k)) := by
  have e : (List.range moves.length).map (descriptorAt k moves) = moves.map (swapDescriptor k) := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp only [List.getElem_map,List.getElem_range]
      exact descriptor_exact moves ⟨j, by simpa using h₂⟩
  rw [← Task.forest_map, e,Task.forest_send]

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recharging named prefix traversal clocks at a common descriptor degree -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip

variable {X : Type} {r : Regime X} {n w : X → ℕ}

/-- Raising the real clock of a concrete command retains that command on tape. -/
theorem price {c : Cmd} {u v : X → Tree} {a b : X → ℝ} (C : ℕ)
    (h : EffectiveTask.Runs c (fun i => ⌈a i⌉₊) u v) (ht : ∀ i, a i ≤ C*b i) :
    EffectiveTask.Runs c (fun i => ⌈b i⌉₊) u v := by
  apply h.bound (C+1)
  intro i
  have step : a i ≤ (C*⌈b i⌉₊ : ℕ) := by
    push_cast
    exact (ht i).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg C))
  have := Nat.ceil_le.mpr step
  rw [Nat.succ_mul,Nat.mul_succ]; omega

/-- Polynomial header costs, charged once per record on the canonical prefix
packet, remain polynomial in the caller's own descriptor scale. -/
theorem rebase (size : X → ℕ) (hs : Dom r.scale size) (d : ℕ) : ∃ e C : ℕ, ∀ i,
    (n i:ℝ)*(w i+(size i+1:ℝ)^d) ≤ (C:ℝ)*mass r n w e i := by
  obtain ⟨e,C,h⟩ := (hs.add (Dom.const _ 1)).pow d
  refine ⟨e,C+1,fun i => ?_⟩
  have h' : (size i+1:ℝ)^d ≤ C*(r.scale i+1:ℝ)^e := by exact_mod_cast h i
  unfold mass
  push_cast
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have pow : 0 ≤ (r.scale i+1:ℝ)^e := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Nat.cast_nonneg (α:=ℝ) (w i))]

end Controlled.PrefixCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixFlatten
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical command for concatenating the rows of a prefix pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip Loom

/-- Concatenate a forest of rows represented by arbitrary serialized trees. -/
noncomputable def flattenCmd : Cmd := (Easy.flatten (X := Tree)).choose

/-- The same tape command flattens every rectangular block, including empty
row and column series. Its clock charges the size of the actual input forest. -/
theorem flatten_runs {I : Type} {P B : I → Type}
    (s : (i : I) → Series (P i)) (t : (i : I) → Series (B i))
    (v : (i : I) → P i × B i → Tree) :
    let input := stackRun s (fun i a => stripe (t i) (fun b => v i (a,b)))
    EffectiveTask.Runs flattenCmd (fun i => (input i).count) input
      (stackRun (fun i => (s i).cart (t i)) v) := by
  intro input
  let rows (i : I) := (s i).tab (fun a => (t i).tab (fun b => v i (a,b)))
  have encoded (i : I) : input i = send (rows i) := by
    change stripe (s i) _ = send (rows i)
    simp_rw [stripe_eq (t i)]
    exact stripe_eq' (s i) _
  obtain ⟨C,h⟩ := (Easy.flatten (X := Tree)).choose_spec
  refine ⟨C,fun i => ?_⟩
  change ∀ env, Fits.value env flattenCmd 0 (input i) (stripe ((s i).cart (t i)) (v i)) (C*((input i).count+1))
  rw [encoded,cart_eq]
  exact h (rows i)

end Controlled.PrefixCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem split_within {R i : ℕ} (hi : i < R) {leaf : Bool → Cmd} {pair : Cmd}
    (hl : ∀ b, Within R (leaf b)) (hp : Within R pair) :
    Within R (splitRoot i leaf pair) := by
  refine ⟨hi, fun x => ⟨hi, ?_⟩⟩
  cases x with
  | none => trivial
  | some x =>
    cases x with
    | bit b => exact hl b
    | node => exact hp
    | sep => trivial

theorem flood_within {R : ℕ} (indices : List ℕ) (op : ℕ → Cmd)
    (h : ∀ i ∈ indices, Within R (op i)) : Within R (flood indices op) := by
  induction indices with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self, ih fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

theorem forward_within {R i : ℕ} (hi : i < R) {indices : List ℕ}
    (hs : ∀ a ∈ indices, a < R) : Within R (forward i indices) :=
  split_within hi (fun _ => flood_within _ _ hs) ⟨trivial, trivial, flood_within _ _ hs⟩

theorem move_within {R i j u : ℕ} (hi : i < R) (hj : j < R) (hu : u < R) :
    Within R (move i j u) :=
  ⟨forward_within hi (by simpa using hu), forward_within hu (by simpa using hj)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyMapping
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective mapping over a runtime list

One call to a compiled action processes each element. The element is parked on
register one while its tail is processed and returns to register zero before
the action runs. The total shuttle distance is linear in the input size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily
open IntegerMultiplication Code CommonRegisters GeneratorSyntax RegisterWitness

noncomputable def mapBody (c : Cmd) := splitRoot 0 (fun _ => give 0 false)
  ((move 0 1 2).join ((.again 0 : Cmd).join ((move 1 0 2).join (c.join (pack 0)))))

theorem mapBody_within {R : ℕ} (hR : 3 ≤ R) {c : Cmd} (hc : Within R c) :
    Within R (mapBody c) := by
  have h1 : 0 < R := by omega
  exact splitRoot_within.mpr ⟨h1,h1,h1,
    LoomRegisters.move_within (by omega) (by omega) (by omega), trivial,
    LoomRegisters.move_within (by omega) (by omega) (by omega), hc, h1⟩

theorem mapBody_effective {P : Type} [Primcodable P] (c : P → Cmd) (h : Effective ltr c) :
    Effective ltr (fun p => mapBody (c p)) := by
  apply effective_look _ (Computable.const _)
  intro t
  apply (effective_const ltr (.pop 0)).join
  rcases t with _|(_|_|_)
  all_goals first
    | exact effective_const ltr _
    | exact (effective_const (X := P) ltr _).join ((effective_const ltr _).join
        ((effective_const ltr _).join (h.join (effective_const ltr _))))

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleNamedLiftoff
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named program for mapping an arbitrary compiled row command over a strip -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedLiftoff
open IntegerMultiplication Code Code.Task Strip CommonRegisters GeneratorSyntax KernelEffectiveFamily

noncomputable def rowMap (c : Cmd) : Cmd := .tie (mapBody c)

theorem within {R : ℕ} {c : Cmd} (hc : Within R c) :
    Within (max 3 R) (rowMap c) :=
  mapBody_within (Nat.le_max_left ..) (RegisterSelect.within_mono (Nat.le_max_right ..) _ hc)

theorem effective {P : Type} [Primcodable P] (c : P → Cmd) (hc : Effective ltr c) :
    Effective ltr (fun p => rowMap (c p)) := (mapBody_effective c hc).tie

/-- The tagged element type may depend on the strip. Its computation weight
need only cover the row and its serialized input, uniformly within one strip. -/
theorem runs {J : Type} {A : J → Type} (s : ∀ i, Series (A i)) (v u : ∀ i, A i → Tree)
    (w : J → ℝ) (hw : ∀ i, 1 ≤ w i)
    (vol : Volume (fun x : Sigma A => w x.1) (fun x => v x.1 x.2))
    {c : Cmd} (hc : EffectiveTask.Runs c (fun x : Sigma A => ⌈w x.1⌉₊)
      (fun x => v x.1 x.2) (fun x => u x.1 x.2)) :
    EffectiveTask.Runs (rowMap c) (fun i => ⌈((s i).count : ℝ)*w i+1⌉₊)
      (stackRun s v) (stackRun s u) := by
  obtain ⟨C,hc⟩ := hc
  let K := C+100
  have loop (i : J) (l : List (A i)) (env : Env) (r : Deck) :
      Fits (mapBody c :: env) (mapBody c) (pile 0 (forest (v i) l) r) (pile 0 (forest (u i) l) r)
        (K*((forest (v i) l).count+l.length*(⌈w i⌉₊+1))) := by
    let G := mapBody c :: env
    induction l generalizing r with
    | nil =>
      apply (fits_bit (b := false) (c := fun _ => give 0 false) (fits_give false r 0 G)).mono
      simp [forest_nil,Tree.count,K]
    | cons x xs ih =>
      let xt := v i x
      let tl := forest (v i) xs
      let ys := forest (u i) xs
      have save := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) xt G (pile 0 tl r)
      rw [pile_comm 1 _ r 0 tl (by decide)] at save
      have sub := Fits.again0 (ih (pile 1 xt r))
      have back := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) xt G (pile 0 ys r)
      rw [pile_comm 1 _ r 0 ys (by decide)] at back
      have act := hc ⟨i,x⟩ G (pile 0 ys r)
      have pair := fits_pack (u i x) ys r 0 G
      apply (fits_pair (save.join (sub.join (back.join (act.join pair))))).mono
      simp only [xt,K,forest_cons,Tree.count,List.length_cons,Nat.add_mul,Nat.mul_add,
        Nat.mul_one,Nat.one_mul]
      omega
  obtain ⟨B,vb⟩ := stripe_volume s v w vol hw
  let a (i : J) := (stackRun s v i).count + (s i).count*(⌈w i⌉₊+1)
  have raw : EffectiveTask.Runs (rowMap c) a (stackRun s v) (stackRun s u) := by
    refine ⟨K+1,fun i env r => ?_⟩
    have tr := (loop i (s i).explore env r).tie
    simp only [rowMap,a,stackRun,stripe_simple,Series.count]
    apply tr.mono
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  apply raw.bound (B+4)
  intro i
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ w i by linarith [hw i])
  have cq : (⌈w i⌉₊ : ℝ)+1 ≤ 3*w i := by linarith [hw i]
  have hcount := mul_le_mul_of_nonneg_left cq (Nat.cast_nonneg (s i).count (α := ℝ))
  have budget := Nat.le_ceil ((↑(s i).count : ℝ)*w i+1)
  have total : ((a i + 1 : ℕ) : ℝ) ≤ ((B+4 : ℕ) : ℝ)*(⌈((s i).count : ℝ)*w i+1⌉₊+1 : ℕ) := by
    dsimp only [a,stackRun]
    push_cast
    nlinarith [vb i,mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg B (α := ℝ))]
  exact_mod_cast total

end NamedLiftoff

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixNamedRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged execution of a specified command on every row of a Cartesian forest -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip NamedPacked

variable {X : Type} {a b : X → ℝ} {c : Cmd} {q v : X → Tree}

theorem ceilCarry (h : EffectiveTask.Runs c (fun i => ⌈a i⌉₊) q v) (hn : ∀ i,1 ≤ a i)
    (hvol : Volume a q) : CarriesAt c a q v := by
  refine ⟨hn,⟨_,h,3,fun i => ?_⟩,hvol⟩
  have hi := Nat.ceil_lt_add_one (zero_le_one.trans (hn i))
  have := hn i
  norm_num <;> linarith

theorem reprice (h : CarriesAt c a q v) (C : ℕ) (hb : ∀ i,1 ≤ b i) (ht : ∀ i,a i ≤ C*b i) :
    CarriesAt c b q v := ceilCarry (price C h.release ht) hb (h.forget.times hb C ht).small

/-- Row mapping followed by concatenation has a fixed syntactic form for all
Cartesian geometries, row payload types, and reached arrays. -/
theorem rowPass {A B : X → Type} (s : (i : X) → Series (A i)) (t : (i : X) → Series (B i))
    (r : Regime X) (width : X → ℕ) (rate : X → ℝ) (hs : ∀i,1≤(s i).count) (ht : ∀i,1≤(t i).count)
    (hr : ∀ i,1 ≤ rate i) (header : X → Tree) (v out : (i : X) → A i × B i → Tree) {inner : Cmd}
    (h : BreezeAt inner (fun z : Sigma A => rate z.1) (r.pull Sigma.fst)
      (fun z => (t z.1).count) (fun z => width z.1)
      (fun z => .fork (header z.1) (stripe (t z.1) (fun b => v z.1 (z.2,b))))
      (fun z => stripe (t z.1) (fun b => out z.1 (z.2,b)))) :
    BreezeAt ((NamedLiftoff.rowMap inner).join flattenCmd) rate r (fun i => ((s i).cart (t i)).count) width
      (stackRun s (fun i a => .fork (header i) (stripe (t i) (fun b => v i (a,b)))))
      (stackRun (fun i => (s i).cart (t i)) out) := by
  obtain ⟨_,d,step⟩ := h
  let src i (a : A i) := Tree.fork (header i) (stripe (t i) (fun b => v i (a,b)))
  let dst i (a : A i) := stripe (t i) (fun b => out i (a,b))
  let localRate := runrate rate r (fun i => (t i).count) width d
  let G := runrate rate r (fun i => ((s i).cart (t i)).count) width d
  have pos i : 1 ≤ localRate i := one_le_mul_of_one_le_of_one_le (unit_mass ht d i) (hr i)
  have entire i : 1 ≤ G i := one_le_mul_of_one_le_of_one_le
    (unit_mass (fun i => by rw [Series.count_cart]; exact Nat.mul_pos (hs i) (ht i)) d i) (hr i)
  have rateEq i : (s i).count*localRate i = G i := by
    simp only [G,localRate,runrate,mass,Series.count_cart,Nat.cast_mul] <;> ring
  have lift := NamedLiftoff.runs s src dst localRate pos step.small step.release
  have vol := stripe_volume s src localRate step.small pos
  have mapped := ceilCarry lift (fun i => by rw [rateEq]; have := entire i; linarith : ∀ i, 1 ≤ ((s i).count:ℝ)*localRate i+1) vol
  have first : CarriesAt (NamedLiftoff.rowMap inner) G (stackRun s src) (stackRun s dst) :=
    reprice mapped 2 entire (fun i => by rw [rateEq]; have := entire i; norm_num <;> linarith)
  have enough := first.forget.out
  obtain ⟨C,hC⟩ := enough
  have concat := flatten_runs s t out
  have finish : CarriesAt flattenCmd G (stackRun s dst) (stackRun (fun i => (s i).cart (t i)) out) :=
    ⟨entire,⟨_,concat,C+1,fun i => by have := hC i; have := entire i; push_cast <;> linarith⟩,C,hC⟩
  exact ⟨hr,d,first.next finish⟩

end Controlled.PrefixCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixPrepare
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical row-preparation command at all prefix geometries -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip Loom Adic

/-- The semantic index supplies arbitrary tree records. Only the two unary
lengths, the shared header, and the original ordered array are on the tape. -/
structure World (H : Type) where
  p : ℕ
  n : ℕ
  w : ℕ
  shared : H
  cell : Block 2 p × Block 2 n → Tree
  cellBound : ∀ z, (cell z).count ≤ 2*w+1

noncomputable def descriptor {H : Type} (z : World H) := ((tally z.p,tally z.n),z.shared)

noncomputable def regime (H : Type) [Codec H] : Regime (World H) := ⟨size ∘ descriptor,send ∘ descriptor,Dom.base _⟩

noncomputable def count {H : Type} (z : World H) := ((line 2 z.p).cart (line 2 z.n)).count

noncomputable def input {H : Type} [Codec H] (z : World H) :=
  Tree.fork (send (descriptor z)) (stripe ((line 2 z.p).cart (line 2 z.n)) z.cell)

noncomputable def output {H : Type} [Codec H] (z : World H) :=
  stripe (line 2 z.p) (fun a => Tree.fork (send z.shared) (stripe (line 2 z.n) (fun b => z.cell (a,b))))

theorem prepare_rip (H : Type) [Codec H] :
    Rip (regime H) count World.w input output := by
  let s (z : World H) := line 2 z.p
  let t (z : World H) := line 2 z.n
  have hdr : (regime H).Has descriptor := Regime.self
  have hs := Adic.terminal (p := 2) (by decide) (World.p (H := H)) (hdr.ez (Easy.fst.compose Easy.fst))
  have ht := Adic.terminal (p := 2) (by decide) (World.n (H := H)) (hdr.ez (Easy.fst.compose Easy.snd))
  have hv : Manifest _ (World.w (H := H)) World.cell :=
    ⟨2,fun z i => (z.cellBound i).trans (by omega)⟩
  have live := hv.lives (hs.product ht)
  have ns (z : World H) : (s z).count ≤ count z := by
    unfold count; rw [Series.count_cart]; exact Nat.le_mul_of_pos_right _ (ht.1 z)
  have nt (z : World H) : (t z).count ≤ count z := by
    unfold count; rw [Series.count_cart]; exact Nat.le_mul_of_pos_left _ (hs.1 z)
  have pn z := (hs.1 z).trans (ns z)
  have data := Drive.self pn live
  have header := Drive.fetch pn live
  have rules := (header.chain (hs.supply ns)).twice (header.chain (ht.supply nt))
  have rows := Rip.carve s t World.cell rules data hs.1 ht.1 (fun z => (Series.count_cart (s z) (t z)).symm.le)
  exact Rip.coalesce (fun z _ => send z.shared) (fun z a => stripe (t z) (fun b => z.cell (a,b)))
    (header.chain (clones hs ns (send ∘ World.shared) (hdr.ez Easy.snd))) rows

noncomputable def degree (H : Type) [Codec H] := (prepare_rip H).choose

theorem emitted (H : Type) [Codec H] : ∃ c, NamedPacked.CarriesAt c
    (mass (regime H) count World.w (degree H)) input output :=
  NamedPacked.CarriesAt.exists_of_carries (prepare_rip H).choose_spec

noncomputable def prepare (H : Type) [Codec H] : Cmd := (emitted H).choose

theorem preparedAt (H : Type) [Codec H] : NamedPacked.CarriesAt (prepare H)
    (mass (regime H) count World.w (degree H)) input output := (emitted H).choose_spec

end Controlled.PrefixCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named physical routing under a binary prefix

Two unary lengths accompany the shared header on entry. The command carves
out each low-field array, passes its original header to the supplied opcode,
and concatenates the returned rows in their original high-field order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip Loom Adic NamedPacked CommonRegisters GeneratorSyntax Filter

/-- Only the inner opcode varies among candidates with the same header type. -/
noncomputable def command (H : Type) [Codec H] (inner : Cmd) :=
  (prepare H).join ((NamedLiftoff.rowMap inner).join flattenCmd)

theorem command_effective (H : Type) [Codec H] {J : Type} [Primcodable J] {inner : J → Cmd}
    (h : Effective ltr inner) : Effective ltr (fun j => command H (inner j)) :=
  (effective_const ltr _).join ((NamedLiftoff.effective inner h).join (effective_const ltr _))

theorem command_within (H : Type) [Codec H] (R : ℕ) : ∃ S, 0 < S ∧ ∀ c, Within R c → Within S (command H c) := by
  obtain ⟨S,hS,hp,hf⟩ := ((eventually_gt_atTop (max 3 R)).and
    ((RegisterSelect.within_eventually (prepare H)).and (RegisterSelect.within_eventually flattenCmd))).exists
  exact ⟨S,by omega,fun c hc => ⟨hp,RegisterSelect.within_mono hS.le _ (NamedLiftoff.within hc),hf⟩⟩

end Controlled.PrefixCommand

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

theorem pairedGather {α : Type*} [DecidableEq α] (bad good : List α)
    (dn : bad.Nodup) (gn : good.Nodup) (apart : ∀ x ∈ bad, x ∉ good) (size : bad.length ≤ good.length) :
    (∀ x ∈ bad, positionExchanges (bad.zip good) x ∈ good) ∧
    (∀ x, x ∉ bad → x ∉ good → positionExchanges (bad.zip good) x = x) := by
  induction bad generalizing good with
  | nil => simp [positionExchanges]
  | cons u bs ih =>
    cases good with
    | nil => simp at size
    | cons v gs =>
      have B := List.nodup_cons.mp dn
      have G := List.nodup_cons.mp gn
      have off : ∀ x ∈ bs, x ∉ gs := fun x hx h => apart x (by simp [hx]) (by simp [h])
      obtain ⟨land,stay⟩ := ih gs B.2 G.2 off (by simpa using size)
      have offu := apart u List.mem_cons_self
      constructor
      · intro x hx
        change Equiv.swap u v (positionExchanges (bs.zip gs) x) ∈ v::gs
        rcases List.mem_cons.mp hx with rfl|xB
        · rw [stay _ B.1 (fun h => offu (List.mem_cons_of_mem _ h)),Equiv.swap_apply_left]
          exact List.mem_cons_self
        · have h := land x xB
          have nu : positionExchanges (bs.zip gs) x ≠ u := by
            rintro eq; exact offu (List.mem_cons_of_mem _ (eq ▸ h))
          have nv : positionExchanges (bs.zip gs) x ≠ v := fun eq => G.1 (eq ▸ h)
          rw [Equiv.swap_apply_of_ne_of_ne nu nv]
          exact List.mem_cons_of_mem _ h
      · intro x hb hg
        change Equiv.swap u v (positionExchanges (bs.zip gs) x) = x
        have nu : x ≠ u := fun eq => hb (eq ▸ List.mem_cons_self)
        have nv : x ≠ v := fun eq => hg (eq ▸ List.mem_cons_self)
        rw [stay _ (fun h => hb (List.mem_cons_of_mem _ h)) (fun h => hg (List.mem_cons_of_mem _ h)),
          Equiv.swap_apply_of_ne_of_ne nu nv]

noncomputable def reservedMatching (p : Equiv.Perm (Fin k)) (lo hi : ℕ) : Equiv.Perm (Fin k) :=
  let move := positionExchanges (reserveMoves p lo hi)
  (move.trans p).trans move.symm

/-- After conjugating by the generated list, both appointed ends are pointwise fixed. -/
theorem reservedMatching_fixed (p : Equiv.Perm (Fin k)) {lo hi : ℕ} (fit : lo+hi ≤ k)
    (free : lo+hi ≤ (fixedPositions p).card) (x : Fin k)
    (hx : x.val < lo ∨ k-hi ≤ x.val) : reservedMatching p lo hi x = x := by
  let move := positionExchanges (reserveMoves p lo hi)
  obtain ⟨land,stay⟩ := pairedGather (misplaced p lo hi) (available p lo hi)
    ((List.nodup_finRange k).filter _) ((List.nodup_finRange k).filter _)
    (fun j hb hg => (mem_misplaced .. |>.mp hb).2 (mem_available .. |>.mp hg).2)
    (enough p fit free)
  have he : endPosition lo hi x = true := by exact decide_eq_true hx
  have hf : p (move x) = move x := by
    by_cases h : p x = x
    · have stayx : move x = x := stay x (by simp [h]) (by simp [he])
      rwa [stayx]
    · exact (mem_available .. |>.mp (land x (by simp [he,h]))).2
  change move.symm (p (move x)) = x
  rw [hf, Equiv.symm_apply_apply]

theorem reserve_reconstruct (p : Equiv.Perm (Fin k)) (lo hi : ℕ) :
    let move := positionExchanges (reserveMoves p lo hi)
    (move.symm.trans (reservedMatching p lo hi)).trans move = p := by
  ext x
  simp [reservedMatching]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveConjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling conjugation by a list of position transpositions

Each cursor is unary. A swap changes it only to another endpoint already in the
stored list; the fold therefore has a uniform polynomial intermediate-size bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveProgram
open IntegerMultiplication IntegerMultiplication.Code
open NearSquareRoot.Controlled.Reflections

theorem exchange_append {α : Type} [DecidableEq α] (l m : List (α × α)) :
    positionExchanges (l ++ m) = (positionExchanges m).trans (positionExchanges l) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    apply Equiv.ext
    intro i
    change Equiv.swap p.1 p.2 (positionExchanges (ps++m) i) = _
    rw [ih]; rfl

theorem exchange_reverse {α : Type} [DecidableEq α] (l : List (α × α)) :
    positionExchanges l.reverse = (positionExchanges l).symm := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons,exchange_append,ih]
    rfl

end Controlled.ReserveProgram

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

theorem reservedMatching_involutive (p : Equiv.Perm (Fin k)) (inv : Function.Involutive p)
    (lo hi : ℕ) : Function.Involutive (reservedMatching p lo hi) := by
  intro x
  simp [reservedMatching,inv _]

namespace ReserveStage

noncomputable def ofPerm (p : Equiv.Perm (Fin k)) (fit : lo+hi ≤ k)
    (free : lo+hi ≤ (fixedPositions p).card) : ReserveStage k lo hi where
  moves := reserveMoves p lo hi
  inner := ReserveMiddle.middle (reservedMatching p lo hi) lo hi (reservedMatching_fixed p fit free)

noncomputable def act (s : ReserveStage k lo hi) (x : Fin k) : Fin k :=
  let move := positionExchanges s.moves
  move (ReserveMiddle.extend lo hi s.inner (move.symm x))

theorem ofPerm_act (p : Equiv.Perm (Fin k)) (fit : lo+hi ≤ k)
    (free : lo+hi ≤ (fixedPositions p).card) (x : Fin k) :
    (ofPerm p fit free).act x = p x := by
  simp only [act, ofPerm, ReserveMiddle.full_action]
  exact Equiv.congr_fun (reserve_reconstruct p lo hi) x

theorem ofPerm_involutive (p : Equiv.Perm (Fin k)) (fit : lo+hi ≤ k)
    (free : lo+hi ≤ (fixedPositions p).card) (inv : Function.Involutive p) :
    Function.Involutive (ofPerm p fit free).inner :=
  ReserveMiddle.middle_involutive _ _ _ _ (reservedMatching_involutive p inv lo hi)

/-- Every original address permutation has exactly four of these stages, all
sharing the same two reserved widths. -/
noncomputable def four (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2) : List (ReserveStage k lo hi) :=
  (ReserveShort.four p).attach.map fun q =>
    ofPerm q.val (by omega) (cap.trans (ReserveShort.four_short p q.val q.property).2.2)

@[simp] theorem length_four (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2) :
    (four p cap).length = 4 := by simp [four,ReserveShort.four]

theorem four_bounds (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2)
    (s : ReserveStage k lo hi) (hs : s ∈ four p cap) :
    s.moves.length ≤ lo+hi ∧ (∀ e ∈ s.moves, e.1 ≠ e.2) ∧ Function.Involutive s.inner := by
  obtain ⟨⟨q,hq⟩,_,rfl⟩ := List.mem_map.mp hs
  exact ⟨reserveMoves_length q (by omega), reserveMoves_distinct q lo hi,
    ofPerm_involutive q _ _ (ReserveShort.four_short p q hq).1⟩

theorem four_act (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2) (x : Fin k) :
    (four p cap).foldl (fun y s => s.act y) x = p x := by
  simp only [four, List.foldl_map, ofPerm_act]
  change (ReserveShort.four p).attach.foldl (fun y e => e.val y) x = p x
  rw [← List.foldl_map (f := Subtype.val) (g := fun (y : Fin k) (e : Equiv.Perm (Fin k)) => e y),
    List.attach_map_subtype_val, fold_apply, ReserveShort.four_factor]

end ReserveStage
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveIndex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the four-stage descriptor list on a shared header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable def atStage {k lo hi : ℕ} (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2)
    (j : Fin 4) : ReserveStage k lo hi :=
  (ReserveStage.four p cap)[j.val]'(by simp)

theorem atStage_mem {k lo hi : ℕ} (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2)
    (j : Fin 4) : atStage p cap j ∈ ReserveStage.four p cap := List.getElem_mem ..

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveRulers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating a unary field ruler within the full record volume -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveRulers
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom IntegerMultiplication.Code

variable {X : Type} {r : Regime X} {n l : X → ℕ}

/-- Generate the unary layout size when it fits in the combined record volume. -/
theorem tape {t : X → Dims.Tape} (ht : Told r t) (pos : ∀ x, 1 ≤ n x)
    (volume : ∀ x, Dims.room (t x) ≤ n x * (l x + 1)) :
    Rip r n l r.header (fun x => send (tally (Dims.room (t x)))) := by
  apply Rip.relay pos _ (Rip.header pos ht.shape) (Dims.unary.on (fun x => ⟨t x, ht.solid x⟩))
  refine ⟨0, 2, fun x => ?_⟩
  change (Dims.room (t x) : ℝ) + 1 ≤ (2 : ℝ) * mass r n l 0 x
  have bound : (Dims.room (t x) : ℝ) ≤ mass r n l 0 x := by
    simp only [mass, pow_zero]
    exact_mod_cast volume x
  linarith [unit_mass (r := r) (l := l) pos 0 x]

end Controlled.ReserveRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBitAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric action of an arbitrary physical bit permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open IntegerMultiplication

/-- Packed physical words, with bit zero having weight one. -/
noncomputable def addressDigits (k : ℕ) : Fin (2^k) ≃ (Fin k → Bool) where
  toFun x i := x.val.testBit i.val
  invFun w := ⟨Bits.value (List.ofFn w), by simpa using Bits.value_lt (List.ofFn w)⟩
  left_inv x := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · rw [value_bit _ _ (by simpa using hi)]
      simp
    · have h : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hw := Bits.value_lt (List.ofFn (fun j : Fin k => x.val.testBit j.val))
      rw [List.length_ofFn] at hw
      exact (Nat.testBit_eq_false_of_lt (hw.trans_le h)).trans
        (Nat.testBit_eq_false_of_lt (x.isLt.trans_le h)).symm
  right_inv w := by
    funext i
    simpa using value_bit (List.ofFn w) i.val (by simp)

/-- Send source bit i to physical destination p i, preserving its value. -/
noncomputable def bitAddress {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2^k)) :=
  (addressDigits k).trans ((Equiv.arrowCongr p (Equiv.refl Bool)).trans (addressDigits k).symm)

@[simp] theorem bitAddress_testBit {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Fin (2^k)) (i : Fin k) :
    (bitAddress p x).val.testBit (p i).val = x.val.testBit i.val := by
  change addressDigits k ((addressDigits k).symm _) (p i) = _
  simp [Equiv.arrowCongr]
  rfl

@[simp] theorem bitAddress_symm {k : ℕ} (p : Equiv.Perm (Fin k)) : (bitAddress p).symm = bitAddress p.symm := by
  rfl

@[simp] theorem bitAddress_refl (k : ℕ) : bitAddress (Equiv.refl (Fin k)) = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  apply (addressDigits k).injective
  funext i
  exact bitAddress_testBit (Equiv.refl _) x i

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running one reserved matching from a shared P192 header

The header supplies both copies of the exchange list and the header of the
middle program. Each exchange pass reads its copy in the requested direction.
The saved headers and each complete intermediate array fit the same space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveStage
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip NearSquareRoot.Space

noncomputable section

/-- A regime whose scale is at most the register width can afford any of
its polynomial header programs in one linear-volume preparation pass. -/
theorem ripeOfWidth {I : Type} {r : Regime I} {k V : I → ℕ}
    (scale : ∀ i, r.scale i ≤ k i) (array : ∀ i, 2^(k i) ≤ V i) :
    r.ripe (fun i => (V i : ℝ)) := by
  constructor
  · intro i
    change (1 : ℝ) ≤ V i
    exact_mod_cast (show 1 ≤ V i from (Nat.two_pow_pos (k i)).trans_le (array i))
  · intro d
    obtain ⟨C,hC⟩ := polynomial_le_multiple_array_length d
    refine ⟨C,fun i => ?_⟩
    have h₁ := Nat.pow_le_pow_left (Nat.succ_le_succ (scale i)) d
    change (((r.scale i+1)^d : ℕ) : ℝ) ≤ (C : ℝ) * V i
    exact_mod_cast (h₁.trans ((hC (k i)).trans (Nat.mul_le_mul_left C (array i))))

end
end Controlled.ReserveStage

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

theorem partial_moves (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (l : List (Fin k)) (hn : l.Nodup) (lower : ∀ j ∈ l, j < p j) (x : Fin k) :
    positionExchanges (l.map (fun j => (j,p j))) x = if min x (p x) ∈ l then p x else x := by
  induction l with
  | nil => simp [positionExchanges]
  | cons b bs ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp hn
    have hb := lower b (List.mem_cons_self ..)
    have chi := ih nodup (fun j hj => lower j (List.mem_cons_of_mem _ hj))
    change Equiv.swap b (p b) (positionExchanges (bs.map _) x) = _
    rw [chi]
    have hit : min x (p x) = b ↔ x = b ∨ x = p b := by
      constructor
      · intro e
        rcases min_choice x (p x) with h | h
        · exact Or.inl (h.symm.trans e)
        · exact Or.inr ((hp x).symm.trans (congrArg p (h.symm.trans e)))
      · rintro (rfl | rfl)
        · exact min_eq_left hb.le
        · rw [hp, min_eq_right hb.le]
    by_cases hh : min x (p x) = b
    · simp only [hh, fresh, List.mem_cons_self, ↓reduceIte]
      rcases hit.mp hh with rfl | rfl
      · exact Equiv.swap_apply_left ..
      · rw [Equiv.swap_apply_right, hp]
    · obtain ⟨hx, hxb⟩ := not_or.mp (mt hit.mpr hh)
      have hpx : p x ≠ b := fun h => hxb ((hp x).symm.trans (congrArg p h))
      have hpxb : p x ≠ p b := fun h => hx (p.injective h)
      simp only [List.mem_cons, hh, false_or]
      split_ifs <;> exact Equiv.swap_apply_of_ne_of_ne (by assumption) (by assumption)

theorem moves_value (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) :
    positionExchanges (moves p) = p := by
  apply Equiv.ext
  intro x
  have nodup : (ReserveShort.lowerList p).Nodup := (List.nodup_finRange _).filter _
  have lower : ∀ j ∈ ReserveShort.lowerList p, j < p j :=
    fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2
  rw [moves, partial_moves p hp _ nodup lower]
  by_cases eq : x = p x
  · split_ifs <;> first | rfl | exact eq
  · have h : min x (p x) ∈ ReserveShort.lowerList p := by
      rcases lt_or_gt_of_ne eq with h | h
      · simp [ReserveShort.lowerList, min_eq_left h.le, h]
      · simp [ReserveShort.lowerList, min_eq_right h.le, hp x, h]
    simp [h]

theorem fullMoves_value (p : Equiv.Perm (Fin k)) : positionExchanges (fullMoves p) = p := by
  rw [fullMoves, ReserveProgram.exchange_append,
    moves_value (Reflections.first p) (forwardMirror_involutive p),
    moves_value (Reflections.second p) (shiftedMirror_involutive p), Reflections.factor]

end Controlled.ReserveSmall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRowStreams
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear preparation and collection of complete row packets

A single global header supplies the rulers for carving the flat payload into rows.
A second header computation emits one local header per row in physical order.
Shared data can be copied into those local headers before the row kernel runs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {X : Type} {P B : X → Type} {w : X → ℝ} {header shared : X → Tree}
variable (s : (x : X) → Series (P x)) (t : (x : X) → Series (B x))
variable (f : (x : X) → P x × B x → Tree)

/-- Carve a flat cartesian payload and attach the local headers obtained from
the actual global header. The array of records is arbitrary. -/
theorem prepareRowPackets {rowHead : (x : X) → P x → Tree}
    (dims : Carries w header (fun x => rulers (s x) (t x)))
    (emitted : Carries w header (stackRun s rowHead))
    (geometry : ∃ K : ℕ, ∀ x,
      ((s x).count + 1 : ℝ) * ((t x).count + 1) ≤ (K : ℝ) * w x)
    (dataVol : Volume w (stackRun (fun x => (s x).cart (t x)) f)) :
    Carries w (together header (stackRun (fun x => (s x).cart (t x)) f))
      (stackRun s fun x a => Tree.fork (rowHead x a) (stripe (t x) fun b => f x (a,b))) := by
  have getHeader := Carries.dropRight dims.budget dims.small dataVol
  have getData := Carries.dropLeft dims.budget dims.small dataVol
  exact Strip.coalesce s _ _ (getHeader.chain emitted)
    (Strip.carve s t f getData (getHeader.chain dims) geometry)

/-- Concatenate the resulting row forests in physical order. -/
theorem collectRowPackets (positive : ∀ x, 1 ≤ w x)
    (nestedVol : Volume w (stackRun s fun x a => stripe (t x) fun b => f x (a,b))) :
    Carries w (stackRun s fun x a => stripe (t x) fun b => f x (a,b))
      (stackRun (fun x => (s x).cart (t x)) f) :=
  Strip.flatten s t f (Carries.idles positive nestedVol)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRowPackets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded physical execution from a single header and a flat array

The preparation pass carves a flat array into complete rows and attaches each
header. The bounded scan runs the same packed program on every row. A final
linear pass concatenates the output rows in their original physical order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Strip NearSquareRoot.Space
open IntegerMultiplication.Code.Task (forest)

theorem volume_of_count {X : Type} {V : X → ℕ} {f : X → Tree}
    (h : ∀ x, (f x).count ≤ V x) : Volume (fun x => (V x : ℝ)) f :=
  ⟨1, fun x => by simpa only [Nat.cast_one, one_mul] using (Nat.cast_le.mpr (h x) : ((f x).count : ℝ) ≤ V x)⟩

/-- Generate both carving rulers from their two stationary layout programs. -/
theorem packetRulers {Y : Type} {r : Regime Y} {A B : Y → Type}
    {s : (y : Y) → Series (A y)} {t : (y : Y) → Series (B y)}
    (hs : Station r s) (ht : Station r t) :
    ∃ d : ℕ, ∀ V : Y → ℕ,
      (∀ y, max (s y).count (t y).count * (r.scale y + 1)^d ≤ V y) →
      Carries (fun y => (V y : ℝ)) r.header (fun y => rulers (s y) (t y)) := by
  let size y := max (s y).count (t y).count
  have a := hs.supply (n := size) (l := fun _ => 0) (fun _ => le_max_left ..)
  have b := ht.supply (n := size) (l := fun _ => 0) (fun _ => le_max_right ..)
  obtain ⟨d, h⟩ := a.twice b
  refine ⟨d, fun V hV => h.larger fun y => ?_⟩
  simpa only [mass, Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, size] using (Nat.cast_le.mpr (hV y) : (_ : ℝ) ≤ V y)

end Controlled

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
open IntegerMultiplication.Adic IntegerMultiplication.Packed IntegerMultiplication.Loom
open IntegerMultiplication.Code

namespace ChunkSwap

noncomputable abbrev triple (n : ℕ) := (line 2 n).cart ((line 2 n).cart (line 2 n))

end ChunkSwap
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionLayerTable
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_bulk _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_tail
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

/-- Read a partner in the contiguous source chunk of a permutation of the true
address positions. Images in the tail or in any other chunk give an empty entry. -/
noncomputable def chunkRead {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) (i : Fin (k/3)) :
    Option (Fin (k/3)) :=
  let e := threeChunksWithTail k
  match e (v (e.symm (.inl (d,i)))) with
  | .inl (c,j) => if c = s then some j else none
  | .inr _ => none

theorem chunkRead_some {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3)
    (i j : Fin (k/3)) :
    chunkRead v s d i = some j ↔
      v ((threeChunksWithTail k).symm (.inl (d,i))) = (threeChunksWithTail k).symm (.inl (s,j)) := by
  rw [Equiv.eq_symm_apply]
  unfold chunkRead
  dsimp only
  generalize (threeChunksWithTail k) (v ((threeChunksWithTail k).symm (.inl (d,i)))) = p
  cases p with
  | inr _ => simp
  | inl q =>
    rcases q with ⟨c,q⟩
    by_cases h : c=s <;> simp [h]

/-- Opposite tables of an involution are inverse partial matchings. -/
theorem chunkRead_inverse {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (s d : Fin 3) (i j : Fin (k/3)) :
    chunkRead v s d i = some j ↔ chunkRead v d s j = some i := by
  rw [chunkRead_some, chunkRead_some]
  constructor <;> intro h <;> rw [← h,hv]

noncomputable def chunkOf {k : ℕ} (p : Fin k) : Option (Fin 3) :=
  ((threeChunksWithTail k) p).elim (some ∘ Prod.fst) (fun _ => none)

theorem copyChunk {k : ℕ} (v : Equiv.Perm (Fin k)) (w : Fin k → Bool)
    (s d : Fin 3) (i : Fin (k/3)) :
    let x := (threeChunksWithTail k).symm (.inl (d,i))
    copyFrom (chunkRead v s d) (chunkWord w s) (chunkWord w d) i =
      if chunkOf (v x) = some s then w (v x) else w x := by
  let e := threeChunksWithTail k
  let x := e.symm (.inl (d,i))
  have status : (chunkRead v s d i).isSome = decide (chunkOf (v x) = some s) := by
    unfold chunkRead chunkOf
    dsimp only
    change (match e (v x) with
      | .inl (c,j) => if c=s then some j else none
      | .inr _ => none).isSome = decide ((e (v x)).elim (some ∘ Prod.fst) (fun _ => none) = some s)
    generalize e (v x) = z
    cases z with
    | inr _ => rfl
    | inl z =>
      obtain ⟨c,j⟩ := z
      by_cases h : c=s <;> simp [h]
  cases h : chunkRead v s d i with
  | none =>
    have hc : chunkOf (v x) ≠ some s := by simpa [h] using status.symm
    change copyFrom (chunkRead v s d) _ _ i = if chunkOf (v x) = some s then _ else _
    simp [copyFrom,h,hc,chunkWord,x,e]
  | some j =>
    have hc : chunkOf (v x) = some s := by simpa [h] using status.symm
    have image := (chunkRead_some v s d i j).mp h
    change copyFrom (chunkRead v s d) _ _ i = if chunkOf (v x) = some s then _ else _
    rw [ite_eq_left hc]
    simp only [copyFrom,h,chunkWord]
    exact congrArg w image.symm

/-- Run the three directed cross-chunk XORs on the full position word. -/
noncomputable def crossWord {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) (w : Fin k → Bool)
    (x : Fin k) : Bool :=
  let rows := exchangeRows (chunkRead v d s) (chunkRead v s d) (chunkWord w s,chunkWord w d)
  match threeChunksWithTail k x with
  | .inr _ => w x
  | .inl (c,i) => if c=s then rows.1 i else if c=d then rows.2 i else w x

theorem crossWord_value {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (s d : Fin 3) (ne : s ≠ d) (w : Fin k → Bool) (x : Fin k) :
    crossWord v s d w x =
      if (chunkOf x = some s ∧ chunkOf (v x) = some d) ∨
         (chunkOf x = some d ∧ chunkOf (v x) = some s) then w (v x) else w x := by
  let e := threeChunksWithTail k
  obtain ⟨p,rfl⟩ := e.symm.surjective x
  unfold crossWord
  rw [exchangeRows_eq _ _ (chunkRead_inverse v hv d s)]
  cases p with
  | inr j => simp [chunkOf,e]
  | inl p =>
    obtain ⟨c,i⟩ := p
    by_cases cs : c=s
    · subst c
      simp [chunkOf,e,ne,copyChunk]
      split <;> simp_all
    · by_cases cd : c=d
      · subst c
        simp [chunkOf,e,ne.symm,copyChunk]
        split <;> simp_all
      · simp [chunkOf,e,cs,cd]

/-- Execute the nine XORs with the specified auxiliary chunk on the native word. -/
noncomputable def borrowWord {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (c d : Fin 3) (w : Fin k → Bool) (x : Fin k) : Bool :=
  let q := nativeWithin v hv c
  let aux := exchangeRows (borrowIdRead q) (borrowIdRead q)
  let middle := exchangeRows (borrowDownRead q) (borrowUpRead q)
  let rows := aux (middle (aux (chunkWord w c,chunkWord w d)))
  match threeChunksWithTail k x with
  | .inr _ => w x
  | .inl (a,i) => if a=c then rows.1 i else if a=d then rows.2 i else w x

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionReadRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting unary position read tables on full address words

Each direction is represented by one optional unary source index per destination
bit. The row operations read only these tables and the original address word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication.Code

/-- Replace the two named chunk rows of the full word, preserving each residual position. -/
noncomputable def writeRows {k : ℕ} (s d : Fin 3) (rows : (Fin (k/3) → Bool) × (Fin (k/3) → Bool))
    (w : Fin k → Bool) (x : Fin k) : Bool :=
  match threeChunksWithTail k x with
  | .inr _ => w x
  | .inl (c,i) => if c=s then rows.1 i else if c=d then rows.2 i else w x

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRoundAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One native round on three equal chunks

The six unordered chunk pairs determine a fixed sequence of native word
operations. Cross-chunk pairs exchange their matched bits with three XORs.
A diagonal pair borrows a distinct chunk and restores all of its bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.NativeRound

theorem auxiliary_ne (c : Fin 3) : auxiliary c ≠ c := by
  by_cases h : c = 0
  · subst c
    decide
  · simpa [auxiliary,h] using Ne.symm h

/-- Execute the native word operator for a single chunk pair. -/
noncomputable def stage {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (q : Fin 3 × Fin 3) (w : Fin k → Bool) : Fin k → Bool :=
  if q.1 = q.2 then borrowWord v hv q.1 (auxiliary q.1) w else crossWord v q.1 q.2 w

/-- All six operations on a full native word. -/
noncomputable def bulkAction {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (w : Fin k → Bool) : Fin k → Bool :=
  FixedSchedule.pairs.foldl (fun word q => stage v hv q word) w

noncomputable def tag {m : ℕ} (x : Fin (3*m)) : Fin 3 := (chunkOf x).getD 0

theorem chunk_eq_tag {m : ℕ} (x : Fin (3*m)) : chunkOf x = some (tag x) := by
  unfold tag chunkOf
  cases h : threeChunksWithTail (3*m) x with
  | inl p => rfl
  | inr j => exact False.elim (by have := j.isLt; omega)

end Controlled.NativeRound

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

theorem swapWord_twice {k : ℕ} (q : Fin 3 × Fin 3) (w : Fin k → Bool) : swapWord q (swapWord q w) = w := by
  funext x
  obtain ⟨a,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  rcases a with ⟨c,j⟩ | j <;> simp

theorem gather_length (s d : Fin 3) : (gather s d).length ≤ 2 := by decide +revert

theorem gather_distinct (s d : Fin 3) (q : Fin 3 × Fin 3) (h : q ∈ gather s d) : q.1 ≠ q.2 := by
  decide +revert

theorem reindex_trans {k : ℕ} (p q : Equiv.Perm (Fin 3)) (w : Fin k → Bool) :
    reindex p (reindex q w) = reindex (p.trans q) w := by
  funext x
  obtain ⟨v,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases v with
  | inl cj => obtain ⟨c,j⟩ := cj; simp [reindex]
  | inr j => simp [reindex]

theorem reindex_id {k : ℕ} (w : Fin k → Bool) : reindex (Equiv.refl _) w = w := by
  funext x
  obtain ⟨v,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases v with
  | inl cj => obtain ⟨c,j⟩ := cj; simp [reindex]
  | inr j => simp [reindex]

theorem swapFold {k : ℕ} (l : List (Fin 3 × Fin 3)) (w : Fin k → Bool) :
    l.foldl (fun z q => swapWord q z) w = reindex (layout l) w := by
  induction l generalizing w with
  | nil => exact (reindex_id w).symm
  | cons a t ih => exact (ih _).trans (reindex_trans ..)

theorem reindex_chunk {k : ℕ} (p : Equiv.Perm (Fin 3)) (w : Fin k → Bool) (c : Fin 3) :
    chunkWord (reindex p w) c = chunkWord w (p c) := by
  funext i
  simp [chunkWord,reindex]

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

@[simp] theorem cast_massNat (r : Regime I) (n l : I → ℕ) (k : ℕ) (i : I) :
    (massNat r n l k i : ℝ) = mass r n l k i := by simp [massNat, mass]

@[simp] theorem ceil_mass (r : Regime I) (n l : I → ℕ) (k : ℕ) (i : I) :
    ⌈mass r n l k i⌉₊ = massNat r n l k i := by
  rw [← cast_massNat, Nat.ceil_natCast]

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramPassAction
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_bulk _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_tail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Action of the serialized passes of a gathered XOR

The source is chunk two, the destination is chunk one and the residual positions
stay in place. Each destination index occurs in exactly one residue or singleton
pass. Missing and out-of-bounds reads disable the affected bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code

variable {k n : ℕ}

theorem gathered_none (w : Fin k → Bool) : gathered (fun _ => none) w = w := by
  funext x
  obtain ⟨c,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases c with
  | inl a =>
    obtain ⟨d,j⟩ := a
    by_cases e : d = 1 <;> simp [gathered,chunkWord,xorFrom,e]
  | inr a => simp [gathered]

theorem chunk_gathered (read : Fin (k/3) → Option (Fin (k/3))) (w : Fin k → Bool)
    (c : Fin 3) (j : Fin (k/3)) : chunkWord (gathered read w) c j =
      if c = 1 then xorFrom read (chunkWord w 2) (chunkWord w 1) j else chunkWord w c j := by
  simp only [chunkWord,gathered,Equiv.apply_symm_apply]

theorem gathered_twice (read : Fin (k/3) → Option (Fin (k/3))) (w : Fin k → Bool) :
    gathered read (gathered read w) = w := by
  funext x
  obtain ⟨a,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  rcases a with ⟨c,j⟩ | j
  · by_cases e : c=1
    · subst c
      change gathered read (gathered read w) ((threeChunksWithTail k).symm (.inl (1,j))) = chunkWord w 1 j
      simp only [gathered,Equiv.apply_symm_apply,ite_true, if_true]
      cases h : read j <;> simp [xorFrom,h,chunk_gathered]
    · simp [gathered,e]
  · simp [gathered]

theorem collect (g m : ℕ) (read : Fin (k/3) → Option (Fin (k/3))) (w : Fin k → Bool) :
    gathered (fun j => if residuePass g j = m then read j else none)
      (gathered (fun j => if residuePass g j < m then read j else none) w) =
    gathered (fun j => if residuePass g j < m+1 then read j else none) w := by
  funext x
  obtain ⟨a,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases a with
  | inr v => simp [gathered]
  | inl z =>
    rcases z with ⟨c,j⟩
    by_cases ec : c=1
    · subst c
      simp only [gathered,Equiv.apply_symm_apply,ite_true, if_true]
      change xorFrom _ (chunkWord (gathered _ w) 2) (chunkWord (gathered _ w) 1) j = _
      by_cases er : residuePass g j = m
      · simp [xorFrom,er,chunk_gathered]
      · by_cases pre : residuePass g j < m
        · simp [xorFrom,er,pre,show residuePass g j < m+1 by omega,chunk_gathered]
        · simp [xorFrom,er,pre,show ¬ residuePass g j < m+1 by omega,chunk_gathered]
    · simp [gathered,ec]

end Controlled.PositionProgram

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

noncomputable def agrees {k n : ℕ} (h : k / 3 = n / 3) (w : Fin k → Bool) (v : Fin n → Bool) :=
  ∀ c i, chunkWord w c i = chunkWord v c (Fin.cast h i)

end Controlled.PositionProgram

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

theorem guardWidth_realizes (hk : Realizes r k) :
    Realizes r (fun x => guardWidth (k x)) :=
  (Realizes.fix 7).plus ((Realizes.fix 2).times
    (Figure.of_spoken (hk.plus (Realizes.fix 1))).short_log)

theorem thirdRemainder_realizes (hk : Realizes r k) :
    Realizes r (fun x => k x % 3) :=
  hk.rem (Realizes.fix 3)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionPackedDispatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # P192 dispatch of a packed position opcode on a native binary word

The high remainder stays in its original place. The three complete native chunks
use the full read table and residue from the opcode. On an empty pass the finite
P192 program branches before invoking rectangular interchange.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Staff
open IntegerMultiplication.Strip IntegerMultiplication.Loom IntegerMultiplication.Packed

noncomputable section

theorem posGuard (k : ℕ) : 0 < guardWidth k := by unfold guardWidth; omega

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionSingletonStage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Singleton position opcodes from a shared physical descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Staff IntegerMultiplication.Strip IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space

noncomputable section

noncomputable def chunkSlot {k : ℕ} (c : Fin 3) (j : Fin (k/3)) : Fin k :=
  (threeChunksWithTail k).symm (.inl (c,j))

theorem highOrder {k : ℕ} (s d : Fin (k/3)) : chunkSlot 1 d < chunkSlot 2 s := by
  change d.val + k / 3 * 1 < s.val + k / 3 * 2
  omega

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTableHeader
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the physical dispatch header from a position table

The image table determines its width by its list length. The program computes
the logarithmic guard, assembles the opcodes, and supplies the original width
alongside each opcode.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Staff IntegerMultiplication.Carry Reflections

variable {X : Type*} (k : X → ℕ) (p : (x : X) → Equiv.Perm (Fin (k x)))

theorem entry_count {α : Type*} (f : α → Tree) (s : List α) {q : α} (h : q ∈ s) :
    (f q).count ≤ (Task.forest f s).count := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [Task.forest_cons,Tree.count]
    rcases List.mem_cons.mp h with rfl | e
    · omega
    · have u := ih e
      omega

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and high-prefix capacity of a compiled position sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open Filter

theorem tableRate_eq (ρ : ℝ) (k w : ℕ) :
    tableRate ρ k w = ((2^k:ℕ):ℝ) * w * positionRate ρ k := by
  unfold tableRate rowRate positionRate; ring

theorem one_le_positionRate {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) : 1 ≤ positionRate ρ k := by
  unfold positionRate
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_right 1 _)
    (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hρ)

theorem positionRate_mono {ρ : ℝ} (hρ : 0 ≤ ρ) : Monotone (positionRate ρ) := by
  intro k j h
  have log := Nat.clog_mono_right 2 (Nat.succ_le_succ h)
  unfold positionRate
  gcongr

theorem positionFactor_pays {ρ : ℝ} (hρ : 0 ≤ ρ) {m k : ℕ} (h : m ≤ k) :
    2 * positionRate ρ m ≤ positionFactor ρ k :=
  (mul_le_mul_of_nonneg_left (positionRate_mono hρ h) (by norm_num)).trans (Nat.le_ceil _)

theorem positionFactor_time {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    (positionFactor ρ k : ℝ)+1 ≤ 4 * positionRate ρ k := by
  have one := one_le_positionRate hρ k
  have up := Nat.ceil_lt_add_one (a:=2 * positionRate ρ k) (by linarith)
  unfold positionFactor; linarith

/-- The high prefix to serialize the full sweep has logarithmic, fixed-coefficient width. -/
theorem positionFactor_high {ρ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    positionFactor ρ k ≤ 2^(payloadBits (⌈ρ⌉₊+2) k) := by
  have clog : Nat.clog 2 (k+1) ≤ k := Nat.clog_le_of_le_pow (show k < 2^k from Nat.lt_two_pow_self)
  have one : 1 ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have two : 2 ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
  have power := Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil ρ)
  rw [Real.rpow_natCast] at power
  have c : ((1+Nat.clog 2 (k+1):ℕ):ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1+Nat.clog 2 (k+1) ≤ k+1)
  apply (show positionFactor ρ k ≤ (k+1)^(⌈ρ⌉₊+2) from ?_).trans
    (by simpa using payload_capacity (⌈ρ⌉₊+2) k 1 (by decide))
  apply Nat.ceil_le.mpr
  unfold positionRate
  push_cast
  calc
    _ ≤ ((k:ℝ)+1) * (((k:ℝ)+1) * ((k:ℝ)+1)^⌈ρ⌉₊) := by
      push_cast at c power two
      gcongr
    _ = _ := by rw [pow_add]; ring

/-- Time for both logarithmic gathers and the entire guarded interior, measured
against the original address volume. -/
theorem reserve_clock {ρ : ℝ} (hρ : 0 ≤ ρ) (a b k : ℕ) :
    ((payloadBits a k+payloadBits b k+1:ℕ):ℝ) + ((positionFactor ρ k:ℝ)+1) ≤
      (a+b+5:ℕ) * positionRate ρ k := by
  have one : 1 ≤ ((k+1:ℕ):ℝ)^ρ := Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hρ
  have log : ((1+Nat.clog 2 (k+1):ℕ):ℝ) ≤ positionRate ρ k :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) one
  have gather : ((payloadBits a k+payloadBits b k+1:ℕ):ℝ) ≤ (a+b+1:ℕ)*positionRate ρ k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _))
    exact_mod_cast (show payloadBits a k+payloadBits b k+1 ≤ (a+b+1)*(1+Nat.clog 2 (k+1)) by
      unfold payloadBits; rw [Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add]; omega)
  have factor := positionFactor_time hρ k
  push_cast at gather ⊢
  linarith only [gather,factor]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSelectorAlign
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons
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

noncomputable instance columnCodec : (n : ℕ) → Codec (Column n)
  | 0 => inferInstanceAs (Codec Bool)
  | n+1 =>
    letI := columnCodec n
    inferInstanceAs (Codec (Bool × Column n))

/-- The slot-major input. Its first component holds all bits of the first
slot, and each remaining component holds the next complete slot. -/
noncomputable def slots : (n : ℕ) → List (Column n) → Tree
  | 0, xs => send xs
  | n+1, xs => .fork (send (xs.map Prod.fst)) (slots n (xs.map Prod.snd))

theorem column_size : ∀ (n : ℕ) (c : Column n), size c = 2*n+1
  | 0, _ => rfl
  | n+1, c => by
    change 1 + size c.2 + 1 = _
    rw [column_size]
    omega

theorem columns_size (n : ℕ) (xs : List (Column n)) :
    size xs = (2*n+2)*xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons c xs ih => simp only [size_cons, column_size, ih, List.length_cons, Nat.mul_add,
      Nat.mul_one]; omega

theorem bits_size (xs : List Bool) : size xs = 2 * xs.length + 1 :=
  columns_size 0 xs

/-- All delimiter, bit, and tuple constructors in the slot-major layout. -/
theorem slots_count : ∀ (n : ℕ) (xs : List (Column n)),
    (slots n xs).count + 1 = (2*n+2)*(xs.length+1)
  | 0, xs => by
    change size xs + 1 = _
    rw [bits_size]
    omega
  | n+1, xs => by
    have ih := slots_count n (xs.map Prod.snd)
    have hb := bits_size (xs.map Prod.fst)
    simp only [List.length_map] at ih hb
    change size (xs.map Prod.fst) + (slots n (xs.map Prod.snd)).count + 1 + 1 = _
    rw [hb]
    ring_nf at ih ⊢
    omega

/-- The same slots as lists of bare bits, before adding any delimiters. -/
noncomputable def bitStreams : (n : ℕ) → List (Column n) → List (List Bool)
  | 0, xs => [xs]
  | n+1, xs => xs.map Prod.fst :: bitStreams n (xs.map Prod.snd)

/-- The flat address in slot order. -/
noncomputable def flatBits (n : ℕ) (xs : List (Column n)) : List Bool :=
  (bitStreams n xs).flatten

@[simp] theorem flat_length : ∀ (n : ℕ) (xs : List (Column n)),
    (flatBits n xs).length = (n+1)*xs.length
  | 0, xs => by simp [flatBits, bitStreams]
  | n+1, xs => by
    change ((xs.map Prod.fst) ++ flatBits n (xs.map Prod.snd)).length = _
    rw [List.length_append, flat_length, List.length_map, List.length_map, Nat.succ_mul]
    ring

end KernelSelectorAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLookup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

@[simp] theorem sweepBody_within {R : ℕ} (hR : 3 ≤ R) (c : Cmd) :
    Within R (Task.sweepBody c) ↔ Within R c := by
  simp [Task.sweepBody,Within,move,forward,forwardBody,flood,give,pack]
  grind

/-- Tape program of a left-to-right scan with body `c`. -/
noncomputable def foldCommand (c : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie (Task.sweepBody c)))

theorem run_on {X Y : Type*} {c : Cmd} {a : X → ℕ} {p q : X → Tree}
    (h : ∃ C : ℕ, ∀ x env, Fits.value env c 0 (p x) (q x) (C*(a x+1))) (f : Y → X) :
    ∃ C : ℕ, ∀ y env, Fits.value env c 0 (p (f y)) (q (f y)) (C*(a (f y)+1)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun y => h (f y)⟩

theorem run_conform {X : Type*} {c : Cmd} {a b : X → ℕ} {p q p' q' : X → Tree}
    (h : ∃ C : ℕ, ∀ x env, Fits.value env c 0 (p x) (q x) (C*(a x+1)))
    (e : ∀ x, a x = b x) (f : ∀ x, p x = p' x) (g : ∀ x, q x = q' x) :
    ∃ C : ℕ, ∀ x env, Fits.value env c 0 (p' x) (q' x) (C*(b x+1)) := by
  simpa only [funext e, funext f, funext g] using h

open Prog in
/-- `Task.sweep`, stated for the command that it builds. -/
theorem sweep_run {X Y : Type*} {c : Cmd} {p : Y → X → Tree} {w : List X → Y → Tree}
    {a : X → List X → Y → ℕ} {D : List X → Y → Prop}
    (hclosure : ∀ x l y, D (x::l) y → D l y)
    (h : ∃ C : ℕ, ∀ (i : {s : X × List X × Y // D (s.1::s.2.1) s.2.2}) env,
      Fits.value env c 0 (.fork (p i.val.2.2 i.val.1) (w (i.val.1::i.val.2.1) i.val.2.2))
        (w i.val.2.1 i.val.2.2) (C*(a i.val.1 i.val.2.1 i.val.2.2+1))) :
    ∃ C : ℕ, ∀ (i : {s : List X × Y // D s.1 s.2}) env,
      Fits.value env (foldCommand c) 0
        (.fork (Task.forest (p i.val.2) i.val.1) (w i.val.1 i.val.2)) (w [] i.val.2)
        (C*(Task.foldCost (fun x l => a x l i.val.2+(p i.val.2 x).count) i.val.1+1)) := by
  obtain ⟨C,h⟩ := h
  let m := Task.sweepBody c
  refine ⟨100+C,fun ⟨⟨s,y⟩,hs⟩ E r => ?_⟩
  change Fits E (splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie m))) _ _ _
  let g := fun x l => a x l y+(p y x).count
  let Γ := m::E
  have hm : ∀ l, D l y →
    Fits Γ m (pile 1 (Task.forest (p y) l) (pile 0 (w l y) r)) (pile 0 (w [] y) r)
      ((58+C)*Task.foldCost g l) := by
    intro l e
    induction l with
    | nil => exact (fits_bit (b := false) (c := fun _ => Prog.pass) (Fits.pass _)).mono (by simp [Task.foldCost]; omega)
    | cons x l ih =>
      have h₁ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide)
        (p y x) Γ (pile 1 (Task.forest (p y) l) (pile 0 (w (x::l) y) r))
      rw [pile_comm 1 (Task.forest (p y) l) r 0 _ (by decide)] at h₁
      have h₂ := h ⟨(x,l,y),e⟩ Γ (pile 1 (Task.forest (p y) l) r)
      have h₃ := Fits.again0 (ih (hclosure _ _ _ e))
      rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
      -- h₁ input also changed to stack0 outer below x at stack1; reorder back
      have ht := h₁.join ((fits_pack _ _ _ _ _).join (h₂.join h₃))
      rw [← pile_comm 1 _ r 0 (w (x::l) y) (by decide)] at ht
      refine (fits_pair ht).mono ?_
      dsimp only [Task.foldCost,g]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
  change Fits _ _ (pile 0 (.fork _ _) _) _ ((100+C)*(Task.foldCost g s+1))
  refine (fits_pair ((fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) _ E _).join
    ((hm s hs).tie))).mono ?_
  suffices hh : (Task.forest (p y) s).count ≤ Task.foldCost g s by
    rw [Nat.add_mul 100, Nat.add_mul 58]
    have h : C * Task.foldCost g s ≤ C*(Task.foldCost g s+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hz : ∀ l : List X, (Task.forest (p y) l).count ≤ Task.foldCost g l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [Task.forest_cons,Tree.count,Task.foldCost,g]
      dsimp only [g] at ih
      omega
  exact hz s

/-- `Task.foldLeft`, stated for the command that it builds. -/
theorem foldLeft_run {X Y Z : Type*} {c : Cmd} (p : Y → X → Tree) (u : Y → Z → Tree)
    (next : Y → Z → X → Z) (a : Y → X → ℕ) {D : Y → X → Prop}
    (h : ∃ C : ℕ, ∀ (i : {s : X × Z × Y // D s.2.2 s.1}) env,
      Fits.value env c 0 (.fork (p i.val.2.2 i.val.1) (u i.val.2.2 i.val.2.1))
        (u i.val.2.2 (next i.val.2.2 i.val.2.1 i.val.1)) (C*(a i.val.2.2 i.val.1+1))) :
    ∃ C : ℕ, ∀ (x : {s : List X × Z × Y // ∀ v∈s.1, D s.2.2 v}) env,
      Fits.value env (foldCommand c) 0
        (.fork (Task.forest (p x.val.2.2) x.val.1) (u x.val.2.2 x.val.2.1))
        (u x.val.2.2 (x.val.1.foldl (next x.val.2.2) x.val.2.1))
        (C*(costSum (a x.val.2.2) x.val.1+(Task.forest (p x.val.2.2) x.val.1).count+1)) := by
  -- ghost Y' contains original list and seed.
  let Y' := {s : List X × Z × Y // ∀ v∈s.1, D s.2.2 v}
  let z (s : List X) (i : Y') :=
    (i.val.1.take (i.val.1.length - s.length)).foldl (next i.val.2.2) i.val.2.1
  let w (s) (i : Y') := u i.val.2.2 (z s i)
  let f (i : Y') := p i.val.2.2
  let D' (s) (i : Y') := s <:+ i.val.1
  have hm := sweep_run (c := c) (p := f) (w := w) (a := fun x _ y => a y.val.2.2 x) (D := D')
    (fun x l y ⟨q,hq⟩ => ⟨q++[x], by simpa using hq⟩)
    ?_
  · have key := run_on hm (fun i : Y' => ⟨(i.val.1,i), List.suffix_rfl⟩)
    exact run_conform key
      (fun i => Task.foldCost_add (f i) (a i.val.2.2) _)
      (fun i => by simp [w,z,f]) (fun i => by simp [w,z])
  -- prove the step
  let iso : {s : X × List X × Y' // D' (s.1::s.2.1) s.2.2} → {s : X × Z × Y // D s.2.2 s.1} :=
    fun i => ⟨(i.val.1,z (i.val.1::i.val.2.1) i.val.2.2,i.val.2.2.val.2.2),
      i.val.2.2.property _ (i.property.subset List.mem_cons_self)⟩
  refine run_conform (run_on h iso) (by simp [iso]) (by simp [w,iso,f]) ?_
  intro ⟨⟨x,l,i⟩,hee⟩
  change u _ (next _ (z (x::l) i) x) = u _ (z l i)
  congr 1
  obtain ⟨head,hq⟩ := hee
  dsimp at hq
  simp only [z, ← hq, List.length_append, List.length_cons, Nat.add_sub_cancel]
  rw [show head.length+(l.length+1)-l.length=head.length+1 by omega]
  have hh : (head ++ x::l).take (head.length+1) = head ++ [x] := by
    rw [List.take_append]
    simp
  simp [iso, hh, List.foldl_append]

end RegisterLookup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagFold
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the fold over an arity-dependent alphabet and state set -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagFold
open IntegerMultiplication Code CommonRegisters GeneratorSyntax RegisterWitness EffectiveTask

/-- Tape program of P192's left fold. The callback operates on a letter and one
state, both at the top of the caller's stack. -/
noncomputable def command (c : Cmd) :=
  splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie (Task.sweepBody c)))

theorem within {R : ℕ} (hR : 3 ≤ R) (c : Cmd) (hc : Within R c) : Within R (command c) := by
  simp [command,Within,move,forward,forwardBody,flood,give,pack,RegisterLookup.sweepBody_within hR,hc]
  omega

theorem effective {P : Type} [Primcodable P] {c : P → Cmd} (h : Effective ltr c) :
    Effective ltr (fun p => command (c p)) := by
  have sw : Effective ltr (fun p => Task.sweepBody (c p)) :=
    KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
      ((effective_const _ _).join ((effective_const _ _).join (h.join (effective_const _ _))))
  exact KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
    ((effective_const _ _).join sw.tie)

theorem run {A S : Type} (input : A → Tree) (state : S → Tree) (step : S → A → S) (c : Cmd)
    (h : Runs c (fun _ : A × S => 0) (fun u => (input u.1).fork (state u.2))
      (fun u => state (step u.2 u.1))) :
    Runs (command c) (fun u : List A × S => (Task.forest input u.1).count)
      (fun u => (Task.forest input u.1).fork (state u.2)) (fun u => state (u.1.foldl step u.2)) := by
  let U := {p : A × S × Unit // True}
  let V := {p : List A × S × Unit // ∀ x ∈ p.1, True}
  let coords (p : U) := (p.val.1,p.val.2.1)
  let idx (p : List A × S) : V := ⟨(p.1,p.2,()),by simp⟩
  have scan : Runs (command c) (fun p : V => costSum (fun _ : A => 0) p.val.1+(Task.forest input p.val.1).count)
      (fun p => (Task.forest input p.val.1).fork (state p.val.2.1))
      (fun p => state (p.val.1.foldl step p.val.2.1)) :=
    RegisterLookup.foldLeft_run (c := c) (Y := Unit) (fun _ => input)
      (fun _ => state) (fun _ => step) (fun _ _ => 0) (D := fun _ _ => True) (h.on coords)
  have zero (l : List A) : costSum (fun _ : A => 0) l = 0 := by induction l <;> simp_all
  exact (scan.on idx).conform (fun p => by simp [idx,zero]) (fun _ => rfl) (fun _ => rfl)

/-- The fixed empty tally is appended as a seed to a serialized input tree. -/
noncomputable def seed := ((give 0 false).join (pack 0)).join
  (splitRoot 0 (fun _ => .pass) ((move 0 1 2).join ((move 0 3 2).join
    ((move 1 0 2).join ((move 3 0 2).join (pack 0))))))

theorem seed_run : Runs seed Tree.count id (fun t => t.fork (.atom false)) := by
  let nil : Tree := .atom false
  have s : Runs ((give 0 false).join (pack 0)) (fun _ : Tree => 0) id (fun x => nil.fork x) :=
    ⟨5*nil.count+3, fun x env r => by
      change Fits env ((Task.prepare 0 nil).join (pack 0)) (pile 0 x r) (pile 0 (nil.fork x) r) _
      simpa only [Nat.mul_one, Nat.zero_add, Nat.add_assoc, id_eq] using
        (Task.fits_prepare 0 nil env _).join (fits_pack nil x r 0 env)⟩
  let c : Cmd := splitRoot 0 (fun _ => .pass) ((move 0 1 2).join ((move 0 3 2).join
    ((move 1 0 2).join ((move 3 0 2).join (pack 0)))))
  have ex : Runs c (fun x => nil.count+x.count) (fun x => nil.fork x) (fun x => x.fork nil) :=
    by
    refine ⟨90, fun x env r => ?_⟩
    have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) nil env (pile 0 x r)
    have h₂ := fits_move (i := 0) (u := 2) (j := 3) (by decide) (by decide) x env (pile 1 nil r)
    have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) nil env (pile 3 x r)
    have h₄ := fits_move (i := 3) (u := 2) (j := 0) (by decide) (by decide) x env (pile 0 nil r)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at h₁
    rw [pile_comm 3 _ _ 1 _ (by decide)] at h₂
    rw [pile_comm 0 _ _ 3 _ (by decide)] at h₃
    exact (fits_pair (h₁.join (h₂.join (h₃.join (h₄.join (fits_pack _ _ _ _ _)))))).mono
      (by simp only [id_eq]; omega)
  have se := s.comp ex
  -- The source command records both named phases.
  change Runs _ _ _ _ at se
  exact se.bound 2 (fun x => by change 0+(1+x.count)+1 ≤ 2*(x.count+1); omega)

/-- The seeding command, available to other scans. -/
theorem seed_runs : Runs seed Tree.count id (fun t => t.fork (.atom false)) := seed_run

end RegisterTagFold

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank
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

open IntegerMultiplication Code CommonRegisters GeneratorSyntax EffectiveTask

/-- The chronological sweep used by the physical position scheduler. -/
noncomputable def sweepCmd (c : Cmd) : Cmd := RegisterTagFold.command c

theorem effective_sweepCmd {P : Type} [Primcodable P] {cs : P → Cmd} (hc : Effective ltr cs) :
    Effective ltr (sweepCmd ∘ cs) := RegisterTagFold.effective hc

theorem within_sweepCmd {R : ℕ} {c : Cmd} (hR : 3 ≤ R) (hc : Within R c) :
    Within R (sweepCmd c) := RegisterTagFold.within hR c hc

theorem physicalSchedule_run {X A : Type*} {D : X → Type*} {cmd : Cmd}
    (stages : X → List A) (key : X → A → Tree) (box : (x : X) → D x → Tree)
    (run : (x : X) → A → Equiv.Perm (D x)) (charge : X → A → ℕ) (allowance : X → ℕ)
    (step : Runs cmd (fun i : (x : X) × {a // a ∈ stages x} × D x => charge i.1 i.2.1)
      (fun i => .fork (key i.1 i.2.1) (box i.1 i.2.2))
      (fun i => box i.1 (run i.1 i.2.1 i.2.2)))
    (bound : ∀ x, ∀ a ∈ stages x, charge x a + (key x a).count + 1 ≤ allowance x) :
    Runs (sweepCmd cmd) (fun i : (x : X) × D x => (stages i.1).length * allowance i.1 + 1)
      (fun i => .fork (Task.forest (key i.1) (stages i.1)) (box i.1 i.2))
      (fun i => box i.1 ((stages i.1).foldl (fun q a => run i.1 a q) i.2)) := by
  let Y := (x : X) × D x
  let w := fun (l : List A) (y : Y) => box y.1 ((passProduct (run y.1) l).symm y.2)
  let V := fun (l : List A) (y : Y) => ∀ a ∈ l, a ∈ stages y.1
  have loop := RegisterLookup.sweep_run (X := A) (Y := Y) (c := cmd) (p := fun y => key y.1) (w := w)
    (a := fun a _ y => charge y.1 a) (D := V)
    (fun a l y h v hv => h v (List.mem_cons_of_mem a hv)) ?_
  · let terminal (i : (x : X) × D x) : Y := ⟨i.1,passProduct (run i.1) (stages i.1) i.2⟩
    let initial (i : (x : X) × D x) : {s : List A × Y // V s.1 s.2} :=
      ⟨(stages i.1, terminal i),fun _ ha => ha⟩
    have hs := RegisterLookup.run_on loop initial
    replace hs : Runs (sweepCmd cmd) (fun i => Task.foldCost (fun a _ => charge i.1 a + (key i.1 a).count) (stages i.1))
        (fun i => .fork (Task.forest (key i.1) (initial i).val.1) (w (initial i).val.1 (initial i).val.2))
        (fun i => w [] (initial i).val.2) := hs
    have hc (x : X) (l : List A) (hl : ∀ a ∈ l, a ∈ stages x) :
        Task.foldCost (fun a _ => charge x a + (key x a).count) l ≤ l.length * allowance x + 1 := by
      induction l with
      | nil => simp [Task.foldCost]
      | cons a l ih =>
        have h₁ := bound x a (hl a List.mem_cons_self)
        have h₂ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        simp only [Task.foldCost, List.length_cons, Nat.succ_mul]
        omega
    refine (hs.bound 1 (fun i => by
      have := hc i.1 (stages i.1) (fun _ hv => hv)
      omega)).conform (fun _ => rfl) ?_ ?_
    · intro i
      simp [initial, terminal, w]
    · intro i
      simp [initial, terminal, w, passProduct, passProduct_apply]
  · let source (i : {s : A × List A × Y // V (s.1::s.2.1) s.2.2}) :
        (x : X) × {a // a ∈ stages x} × D x :=
      ⟨i.val.2.2.1, ⟨i.val.1, i.property _ List.mem_cons_self⟩,
        (passProduct (run i.val.2.2.1) (i.val.1::i.val.2.1)).symm i.val.2.2.2⟩
    refine RegisterLookup.run_conform (RegisterLookup.run_on step source) (fun _ => rfl) (fun _ => rfl) ?_
    intro i
    simp [source, w, passProduct]

/-- The named sweep command executes the stages in order at the same charged
clock as the physical scheduler. -/
theorem physicalScheduleRuns {X A : Type*} {D : X → Type*}
    (stages : X → List A) (key : X → A → Tree) (box : (x : X) → D x → Tree)
    (run : (x : X) → A → Equiv.Perm (D x)) (charge : X → A → ℕ) (allowance : X → ℕ)
    (c : Cmd)
    (step : Runs c (fun i : (x : X) × {a // a ∈ stages x} × D x => charge i.1 i.2.1)
      (fun i => .fork (key i.1 i.2.1) (box i.1 i.2.2))
      (fun i => box i.1 (run i.1 i.2.1 i.2.2)))
    (bound : ∀ x, ∀ a ∈ stages x, charge x a + (key x a).count + 1 ≤ allowance x) :
    Runs (sweepCmd c) (fun i : (x : X) × D x => (stages i.1).length * allowance i.1 + 1)
      (fun i => .fork (Task.forest (key i.1) (stages i.1)) (box i.1 i.2))
      (fun i => box i.1 ((stages i.1).foldl (fun q a => run i.1 a q) i.2)) :=
  physicalSchedule_run stages key box run charge allowance step bound

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named four-stage position program

Each physical stage consumes, in order, the innermost forward swap-list key,
the middle table and both geometry widths, and the inverse swap-list key.
The command emitter parks exactly the headers of the later stages.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space
open CommonRegisters GeneratorSyntax EffectiveBoundedTask KernelEffectiveFamily

variable {k lo hi : ℕ}

/-- A shared stage body, with one named command in each of its three slots. -/
noncomputable def stageCmd (forward middle backward : Cmd) : Cmd :=
  ((rightCmd (rightCmd forward)).join (rightCmd middle)).join backward

noncomputable def underCmd (c : Cmd) := rightCmd (rightCmd (rightCmd c))

noncomputable def fourCmd (row : Cmd) : Cmd :=
  (((underCmd (underCmd (underCmd row))).join (underCmd (underCmd row))).join (underCmd row)).join row

theorem stage_effective {P : Type} [Primcodable P] {a b c : P → Cmd}
    (ha : Effective ltr a) (hb : Effective ltr b) (hc : Effective ltr c) :
    Effective ltr (fun p => stageCmd (a p) (b p) (c p)) :=
  ((effective_right (effective_right ha)).join (effective_right hb)).join hc

theorem stage_within {R : ℕ} (hr : 3 ≤ R) {a b c : Cmd}
    (ha : Within R a) (hb : Within R b) (hc : Within R c) : Within R (stageCmd a b c) :=
  ⟨⟨within_right hr (within_right hr ha),within_right hr hb⟩,hc⟩

theorem under_effective {P : Type} [Primcodable P] {a : P → Cmd} (h : Effective ltr a) :
    Effective ltr (fun p => underCmd (a p)) := effective_right (effective_right (effective_right h))

theorem under_within {R : ℕ} (hr : 3 ≤ R) {c : Cmd} (h : Within R c) :
    Within R (underCmd c) := within_right hr (within_right hr (within_right hr h))

theorem four_effective {P : Type} [Primcodable P] {row : P → Cmd} (h : Effective ltr row) :
    Effective ltr (fun p => fourCmd (row p)) :=
  (((under_effective (under_effective (under_effective h))).join
      (under_effective (under_effective h))).join (under_effective h)).join h

theorem four_within {R : ℕ} (hr : 3 ≤ R) {row : Cmd} (h : Within R row) :
    Within R (fourCmd row) :=
  ⟨⟨⟨under_within hr (under_within hr (under_within hr h)),
       under_within hr (under_within hr h)⟩,under_within hr h⟩,h⟩

end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary normalized stream templates at even child widths

A column letter contains two bits of each fixed axis, so a child call on one axis
uses an even number of bits. A program has a fixed number of input and output rows.
Its finite instructions describe particular stream operations and record the number
of calls on individual rows. All address widths use the same instructions. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset

/-- Ideal normalized transform on a bank of independent rows. -/
noncomputable def target (A W h : ℕ) : RowMatrix A h W W :=
  fun ⟨b,y⟩ ⟨a,x⟩ => if a = b then ∏ c, ∏ j, pairEntry (y c j) (x c j) else 0

/-- Every even child width, with the same rational instructions. -/
noncomputable def Correct {A W : ℕ} (p : Plan A W W) : Prop := ∀ h, p.eval h = target A W h

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableDyadicCoefficient
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact conversion between finite-validator and pass coefficients -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelComputableDyadic

noncomputable def coefficient (x : Code) : KernelPass.Coefficient := ((x.1.1 : ℤ) - x.1.2, x.2)

noncomputable def ofCoefficient (x : KernelPass.Coefficient) : Code := ((x.1.toNat, (-x.1).toNat), x.2)

@[simp] theorem coefficient_ofCoefficient (x : KernelPass.Coefficient) :
    coefficient (ofCoefficient x) = x := by
  obtain ⟨z,e⟩ := x
  apply Prod.ext
  · change (z.toNat : ℤ) - (-z).toNat = z
    omega
  · rfl

@[simp] theorem value_coefficient (x : Code) : KernelPass.value (coefficient x) = value x := by
  simp [KernelPass.value, coefficient, value]

@[simp] theorem value_ofCoefficient (x : KernelPass.Coefficient) :
    value (ofCoefficient x) = KernelPass.value x := by
  rw [← value_coefficient, coefficient_ofCoefficient]

end KernelComputableDyadic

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
open KernelPass Finset

noncomputable def packColumn (A : ℕ) : Column A ≃ Fin (4^A) :=
  (Equiv.piCongrRight fun _ : Fin A => packSig 2).trans finFunctionFinEquiv

noncomputable def pack (A h : ℕ) : Addr A h ≃ Fin ((4^A)^h) :=
  (Equiv.piCongrRight fun _ : Fin h => packColumn A).trans finFunctionFinEquiv

theorem letter_pack {A h : ℕ} (x : Addr A h) (c : Fin h) :
    letter A (pack A h x).val c.val = (packColumn A (x c)).val := digit_equiv _ _

theorem pairAt_packColumn {A : ℕ} (x : Column A) (a : Fin A) :
    pairAt (packColumn A x).val a.val = (packSig 2 (x a)).val := digit_equiv _ _

theorem bitAt_packColumn {A : ℕ} (x : Column A) (a : Fin A) (j : Fin 2) :
    bitAt (packColumn A x).val a.val j.val = (x a j).val := by
  rw [bitAt, pairAt_packColumn, digit_packSig]

end KernelComputableAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableSelector
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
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

open KernelPass KernelComputableAddress Finset
open KernelComputableDyadic (Code)

noncomputable def test (A q : ℕ) (masks : List ℕ) (c : Column A) (j : Fin q) : ZMod 2 :=
  (digit 2 (masks.getD (packColumn A c).val 0) j.val : ℕ)

noncomputable def entry (A h q : ℕ) (masks : List ℕ) (values : List Code) (y x : ℕ) : Code :=
  if x = y then values.getD (index A h q masks x) KernelComputableDyadic.zero else KernelComputableDyadic.zero

noncomputable def table {q : ℕ} (values : List Code) (s : Fin q → ZMod 2) : Coefficient :=
  KernelComputableDyadic.coefficient (values.getD (packSig q s).val KernelComputableDyadic.zero)

theorem parity_pack {A h q : ℕ} (masks : List ℕ) (x : Addr A h) (j : Fin q) :
    parity A h masks (pack A h x) j = ((∑ c, test A q masks (x c)) j).val := by
  unfold parity
  rw [← Fin.sum_univ_eq_sum_range, ← ZMod.val_natCast]
  simp only [letter_pack, Nat.cast_sum, Finset.sum_apply, test]

theorem index_pack {A h q : ℕ} (masks : List ℕ) (x : Addr A h) :
    index A h q masks (pack A h x) = (packSig q (∑ c, test A q masks (x c))).val := by
  let f : Fin q → Fin 2 := ∑ c, test A q masks (x c)
  have eq := finFunctionFinEquiv_apply f
  apply Eq.trans _ eq.symm
  rw [index, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => congrArg (· * 2^j.val) (parity_pack _ _ j))

theorem entry_eval {A h q : ℕ} (masks : List ℕ) (vs : List Code) (y x : Addr A h) :
    KernelComputableDyadic.value (entry A h q masks vs (pack A h y) (pack A h x)) =
      (Plan.scale q (test A q masks) (table vs)).eval h (0,y) (0,x) := by
  by_cases he : x = y
  · subst y
    simp only [entry, ite_true, if_true, index_pack, Plan.eval, table, KernelComputableDyadic.value_coefficient]
  · have hn : (pack A h x).val ≠ (pack A h y).val := fun t => he ((pack A h).injective (Fin.ext t))
    simp [entry, hn, Plan.eval, he, KernelComputableDyadic.value, KernelComputableDyadic.zero]

noncomputable def encodeTests {A q : ℕ} (f : Column A → Fin q → ZMod 2) : List ℕ :=
  List.ofFn fun k : Fin (4^A) => (packSig q (f ((packColumn A).symm k))).val

theorem test_encode {A q : ℕ} (f : Column A → Fin q → ZMod 2) : test A q (encodeTests f) = f := by
  funext c j
  simp [test, encodeTests, List.getD, digit_packSig]

noncomputable def encodeTable {q : ℕ} (f : (Fin q → ZMod 2) → Coefficient) : List Code :=
  List.ofFn fun k : Fin (2^q) => KernelComputableDyadic.ofCoefficient (f ((packSig q).symm k))

theorem table_encode {q : ℕ} (f : (Fin q → ZMod 2) → Coefficient) : table (encodeTable f) = f := by
  funext x
  simp [table, encodeTable, List.getD]

variable {X : Type*} [Primcodable X]

theorem primrec_entry {A h q x y : X → ℕ} {masks : X → List ℕ} {vs : X → List Code}
    (hA : Primrec A) (hh : Primrec h) (hq : Primrec q) (hM : Primrec masks)
    (hV : Primrec vs) (hy : Primrec y) (hx : Primrec x) :
    Primrec fun u => entry (A u) (h u) (q u) (masks u) (vs u) (y u) (x u) :=
  Primrec.ite (Primrec.eq.comp hx hy)
    ((Primrec.list_getD KernelComputableDyadic.zero).comp hV (primrec_index hA hh hq hM hx)) (Primrec.const KernelComputableDyadic.zero)

end KernelComputableSelector

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonEquiv
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

theorem vanish_iff [FiniteDimensional ℚ V] (step : γ → Module.End ℚ V)
    (v : V) (observe : V →ₗ[ℚ] ℚ) :
    (∀ w, observe (walk step v w) = 0) ↔
      ∀ w : List γ, w.length < Module.finrank ℚ V → observe (walk step v w) = 0 := by
  refine ⟨fun h w _ => h w, fun h w => ?_⟩
  obtain ⟨n, hn, stable⟩ := stable_by_dimension step v
  have sub : reach step v n ≤ LinearMap.ker observe :=
    Submodule.span_le.mpr (by
      rintro x ⟨u,hu,rfl⟩
      exact h u (hu.trans_le hn))
  exact sub (walk_mem_stable step v stable w)

end Reachable

theorem walk_matrix {γ : Type*} {d : ℕ}
    (L : γ → Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ) (w : List γ) :
    walk (fun a => (L a).mulVecLin) v w = (w.map L).prod *ᵥ v := by
  induction w with
  | nil => simp [walk]
  | cons a w ih =>
    simp [walk, ih, Matrix.mulVec_mulVec]

/-- Two matrix representations with possibly different state dimensions
agree at every width if they agree below their combined dimension. -/
theorem equal_iff_short {γ : Type*} {d e : ℕ}
    (u₁ : Fin d → ℚ) (L₁ : γ → Matrix (Fin d) (Fin d) ℚ) (v₁ : Fin d → ℚ)
    (u₂ : Fin e → ℚ) (L₂ : γ → Matrix (Fin e) (Fin e) ℚ) (v₂ : Fin e → ℚ) :
    (∀ w, weight u₁ L₁ v₁ w = weight u₂ L₂ v₂ w) ↔
      ∀ w : List γ, w.length < d + e → weight u₁ L₁ v₁ w = weight u₂ L₂ v₂ w := by
  let step (a : γ) := ((L₁ a).mulVecLin).prodMap (L₂ a).mulVecLin
  let observe : ((Fin d → ℚ) × (Fin e → ℚ)) →ₗ[ℚ] ℚ :=
    (dotProductBilin ℚ ℚ u₁).comp (LinearMap.fst ..) -
    (dotProductBilin ℚ ℚ u₂).comp (LinearMap.snd ..)
  have paired (w : List γ) :
      walk step (v₁,v₂) w =
        (walk (fun a => (L₁ a).mulVecLin) v₁ w, walk (fun a => (L₂ a).mulVecLin) v₂ w) := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [walk, ih, step]
  simpa only [paired, walk_matrix, observe, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, dotProductBilin_apply_apply,
    sub_eq_zero, weight, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
    vanish_iff step (v₁,v₂) observe

theorem equivalent_iff {γ : Type*} [Fintype γ] {d e : ℕ}
    (u₁ : Fin d → ℚ) (L₁ : γ → Matrix (Fin d) (Fin d) ℚ) (v₁ : Fin d → ℚ)
    (u₂ : Fin e → ℚ) (L₂ : γ → Matrix (Fin e) (Fin e) ℚ) (v₂ : Fin e → ℚ) :
    equivalent u₁ L₁ v₁ u₂ L₂ v₂ = true ↔
      ∀ w, weight u₁ L₁ v₁ w = weight u₂ L₂ v₂ w :=
  (equalBelow_iff ..).trans (equal_iff_short ..).symm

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

namespace Series

theorem same_iff {γ : Type*} [Fintype γ] (P Q : Series γ) :
    P.same Q = true ↔ ∀ w, P.eval w = Q.eval w := equivalent_iff ..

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

theorem ofEquiv_eval [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin d)
    (u : ι → ℚ) (L : γ → Matrix ι ι ℚ) (v : ι → ℚ) (w : List γ) :
    (ofEquiv e u L v).eval w = u ⬝ᵥ ((w.map L).prod *ᵥ v) := by
  have hprod : ∀ xs : List γ,
      (xs.map (fun a => (L a).submatrix e.symm e.symm)).prod =
      (xs.map L).prod.submatrix e.symm e.symm := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih]
  unfold eval weight ofEquiv
  dsimp only
  rw [hprod, submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

theorem scale_eval (c : ℚ) (P : Series γ) (w : List γ) :
    (scale c P).eval w = c * P.eval w := by
  exact smul_dotProduct c P.initial ((w.map P.letter).prod *ᵥ P.final)

theorem entry_eval (L : γ → Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) (w : List γ) :
    (entry L i j).eval w = (w.map L).prod i j := by
  change Pi.single i (1 : ℚ) ⬝ᵥ ((w.map L).prod *ᵥ (Pi.single j 1)) = _
  rw [single_one_dotProduct, mulVec_single_one]
  rfl

theorem letterProduct_eval (c : γ → ℚ) (w : List γ) :
    (letterProduct c).eval w = (w.map c).prod := by
  rw [letterProduct, entry_eval]
  have h (xs : List γ) :
      (xs.map (fun a => Matrix.scalar (Fin 1) (c a))).prod =
        Matrix.scalar (Fin 1) (xs.map c).prod := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, map_mul]
  rw [h]
  simp [Matrix.scalar_apply]

theorem constant_eval (c : ℚ) (w : List γ) : (constant c).eval w = c := by
  simp [constant, scale_eval, letterProduct_eval]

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

noncomputable def productOn {S : Type*} [Fintype S] [DecidableEq S]
    (L : O × I → Matrix S S ℚ) {f : ℕ} (x : Fin f → O) (z : Fin f → I) :=
  ((columns x z).map L).prod

theorem productOn_zero {S : Type*} [Fintype S] [DecidableEq S]
    (L : O × I → Matrix S S ℚ) (x : Fin 0 → O) (z : Fin 0 → I) :
    productOn L x z = 1 := rfl

end KernelAutomatonEquiv.Series

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCertificate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- The rational word series for one output/input row pair of a program. -/
noncomputable def series {A i o : ℕ} :
    Plan A i o → Fin o → Fin i → Series (Column A × Column A)
  | .mix coeff, b, a => (push id).scale (value (coeff b a))
  | .xor g, _, _ => push (xorColumn g)
  | .scale _ test table, _, _ => phaseSeries test (value ∘ table)
  | .child axis, _, _ => Series.letterProduct (fun ⟨y,x⟩ => childEntry axis y x)
  | .seq p q, b, a => sumSeries fun c => (p.series b c).compose (q.series c a)
  | .parallel p q, b, a =>
      Fin.addCases (fun l => Fin.addCases (fun k => p.series l k) (fun _ => Series.constant 0) a)
        (fun r => Fin.addCases (fun _ => Series.constant 0) (fun k => q.series r k) a) b

end Plan

/-- Target word series for one pair of independent rows. -/
noncomputable def targetSeries (A : ℕ) {W : ℕ} (b a : Fin W) : Series (Column A × Column A) :=
  if a = b then
    Series.letterProduct (fun ⟨y,x⟩ => ∏ j, pairEntry (y j) (x j))
  else Series.constant 0

/-- A terminating finite certificate check for all widths. -/
noncomputable def Plan.certified {A W : ℕ} (p : Plan A W W) : Bool :=
  decide (∀ b a, (p.series b a).same (targetSeries A b a) = true)

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCutoff
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite width bound for direct evaluation of normalized templates

It suffices to check the rational matrices of the program on inputs up to a
width computed from its syntax and row dimensions. This uses no arithmetic
on weighted-automaton transition matrices in the decision procedure. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open KernelAutomatonEquiv Matrix Finset

/-- Common dimension bound for all row-pair series of one program. -/
noncomputable def Plan.stateBound {A i o : ℕ} : Plan A i o → ℕ
  | .mix _ | .xor _ | .child _ => 1
  | .scale q _ _ => 2^q
  | @Plan.seq _ _ j _ p q => j*(p.stateBound*q.stateBound) + 1
  | .parallel p q => max 1 (max p.stateBound q.stateBound)

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputablePacked
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting raw prefix instructions as typed programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open KernelComputableDyadic KernelComputableAddress

structure Packed (A : ℕ) where
  i : ℕ
  o : ℕ
  plan : Plan A i o

namespace Packed

variable {A : ℕ}

noncomputable def shape (p : Packed A) : Shape := ((p.i,p.o),p.plan.calls,p.plan.stateBound)

noncomputable abbrev Represents (h : ℕ) (p : Packed A) (t : KernelComputableMatrix.Table) : Prop :=
  KernelComputableMatrix.Represents (p.i * (4^A)^h) (KernelComputableMatrix.bankIndex (pack A h))
    (KernelComputableMatrix.bankIndex (pack A h)) t (p.plan.eval h)

noncomputable def empty (A : ℕ) : Packed A := ⟨0,0,.mix (fun _ _ => (0,0))⟩
noncomputable def zeroRow (A : ℕ) : Packed A := ⟨1,1,.mix (fun _ _ => (0,0))⟩

noncomputable def leaf (A : ℕ) (op : Op) : Packed A :=
  if op.1 = 0 then
    ⟨arg op 0,arg op 1,.mix (fun b a => coefficient (op.2.2.getD (b.val*arg op 0+a.val) zero))⟩
  else if op.1 = 1 then
    if ha : arg op 0 < A then
      if hb : arg op 1 < A then ⟨1,1,.xor (⟨_,ha⟩,⟨_,hb⟩)⟩ else zeroRow A
    else zeroRow A
  else if op.1 = 2 then
    ⟨1,1,.scale (arg op 0) (KernelComputableSelector.test A (arg op 0) op.2.1.tail)
      (KernelComputableSelector.table op.2.2)⟩
  else if op.1 = 3 then
    if ha : arg op 0 < A then ⟨1,1,.child ⟨_,ha⟩⟩ else zeroRow A
  else empty A

noncomputable def seq (p q : Packed A) : Packed A :=
  if hj : q.o = p.i then ⟨q.i,p.o,p.plan.seq (hj ▸ q.plan)⟩ else empty A

noncomputable def parallel (p q : Packed A) : Packed A :=
  ⟨p.i+q.i,p.o+q.o,p.plan.parallel q.plan⟩

noncomputable def algebra (A : ℕ) : Algebra (Packed A) := ⟨empty A,leaf A,seq,parallel⟩

noncomputable def decode (A : ℕ) (ops : List Op) : Packed A := (algebra A).parse ops

theorem leaf_shape (A : ℕ) (op : Op) : (leaf A op).shape = Shape.leaf A op := by
  unfold leaf Shape.leaf
  split_ifs <;> rfl

theorem seq_shape (p q : Packed A) : (seq p q).shape = Shape.seq p.shape q.shape := by
  obtain ⟨i,o,p⟩ := p
  obtain ⟨k,j,q⟩ := q
  by_cases h : j = i
  · subst i
    have hs : seq (mk j o p) (mk k j q) = mk k o (p.seq q) := by
      simp only [seq, dite_eq_ite, ite_true, if_true]
    rw [hs]
    change _ = if j = j then _ else _
    rw [ite_eq_left rfl]
    rfl
  · have hs : seq (mk i o p) (mk k j q) = empty A := dite_eq_right h
    rw [hs]
    change _ = if j = i then _ else _
    rw [ite_eq_right h]
    rfl

theorem decode_shape (A : ℕ) (ops : List Op) :
    (decode A ops).shape = (Shape.algebra A).parse ops :=
  parse_map shape rfl (leaf_shape A) seq_shape (fun _ _ => rfl) ops

end Packed
end KernelPass.ComputableSyntax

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

variable {U H R : Type} {A i j o : ℕ}

/-- The four primitive instructions operate on width-checked mathematical rows. -/
structure Ops (A : ℕ) (l : Layout U H R) where
  mix : ∀ {i o}, (Fin o → Fin i → Coefficient) → ∀ u, Rows l u i → Rows l u o
  xor : Fin A × Fin A → ∀ u, l.Row u → l.Row u
  scale : ∀ q, (Column A → Fin q → ZMod 2) → ((Fin q → ZMod 2) → Coefficient) → ∀ u, l.Row u → l.Row u
  child : Fin A → ∀ u, l.Row u → l.Row u

/-- The rounded implementation of a plan, with the same evaluation order as the physical code. -/
noncomputable def Ops.applyPlan {l : Layout U H R} (f : Ops A l) : ∀ {i o}, Plan A i o → ∀ u, Rows l u i → Rows l u o
  | _, _, .mix c, u, x => f.mix c u x
  | _, _, .xor g, u, x => fun _ => f.xor g u (x 0)
  | _, _, .scale q t c, u, x => fun _ => f.scale q t c u (x 0)
  | _, _, .child a, u, x => fun _ => f.child a u (x 0)
  | _, _, .seq p q, u, x => f.applyPlan p u (f.applyPlan q u x)
  | _, _, @Plan.parallel _ i j _ _ p q, u, x =>
    Fin.append (f.applyPlan p u fun a => x (a.castAdd j)) (f.applyPlan q u fun b => x (b.natAdd i))

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChecked
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev Guards (A : ℕ) (l : Layout U H R) := ∀ {i o}, Plan A i o → ∀ u, Rows l u i → Prop

/-- Each guard is checked on the actual row bank reaching the instruction. -/
noncomputable def Ready (f : Ops A l) (G : Guards A l) : ∀ {i o}, Plan A i o → ∀ u, Rows l u i → Prop
  | _, _, .seq p q, u, x => Ready f G q u x ∧ Ready f G p u (f.applyPlan q u x)
  | _, _, @Plan.parallel _ i j _ _ p q, u, x =>
    Ready f G p u (fun a => x (a.castAdd j)) ∧ Ready f G q u (fun b => x (b.natAdd i))
  | _, _, p, u, x => G p u x

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

/-- Attach an operand literal to a stack command. -/
noncomputable def withLiteral (z : Tree) (c : Cmd) : Cmd := ((Task.prepare 0 z).join (pack 0)).join c

theorem effective_tally_prepare [Fintype Ltr] : Effective ltr (fun i : ℕ => Task.prepare 0 (send (tally i))) := by
  let root := Task.prepare 0 (send (tally 0))
  let step := (Task.prepare 0 (send ())).join (pack 0)
  have h := Computable.nat_rec (σ := File) Computable.id (Computable.const (file ltr root))
    (primrec_joinFile.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (file ltr step))).to₂
  apply h.of_eq
  intro i
  change Nat.rec (file ltr root) (fun _ acc => joinFile acc (file ltr step)) i = file ltr (Task.prepare 0 (send (tally i)))
  induction i with
  | zero => rfl
  | succ i ih =>
    change joinFile _ _ = _
    rw [ih,joinFile_file,tally_succ]
    rfl

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named width guard for the position commands

The cutoff is emitted as a unary literal. The fixed comparison command reads
the actual table length and retains the original table and data for the
selected branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space
open CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter

noncomputable section

theorem reindex {P Q : Type} [Primcodable P] [Primcodable Q]
    (emit : Q → Cmd) (param : P → Q) (hc : Effective ltr emit) (hp : Computable param) :
    Effective ltr (fun p => emit (param p)) :=
  hc.comp hp

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandPrepare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the twelve keys of the four-stage position command

A single bounded command accepts the unary reserve widths and permutation
table next to an arbitrary data tree. It leaves the stage headers nested in
the order in which the four framed commands consume them.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.Space NearSquareRoot.CommonRegisters NearSquareRoot.GeneratorSyntax

noncomputable section

/-- The ghost inputs for one fixed preparation command. All geometry and all
payload trees satisfying the common external volume bound belong to its domain. -/
structure PreCase where
  k : ℕ
  lo : ℕ
  hi : ℕ
  perm : Equiv.Perm (Fin k)
  cap : lo+hi ≤ k/2-2
  V : ℕ
  array : 2^k ≤ V
  data : Tree
  fits : data.count ≤ V

noncomputable def PreCase.stage (x : PreCase) (j : Fin 4) : ReserveStage x.k x.lo x.hi :=
  ReserveProgram.atStage x.perm x.cap j

attribute [local irreducible] ReserveProgram.atStage ReserveStage.four

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramRowTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical payload coordinates and physical row size -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip IntegerMultiplication.Loom

/-- Tabulating a payload on its natural indices preserves its serialized order. -/
theorem stripe_natural_follow {A : Type} (u : Series A) (f : A → Tree) :
    stripe (Series.natural u.count) (fun i => f (u.follow i)) = stripe u f := by
  rw [stripe_eq,stripe_eq]
  apply congrArg send
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [Series.tab,List.getElem_map,Series.natural,Series.fixed,List.getElem_finRange,
      Series.follow, Fin.val_cast]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomDeck
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters Space Filter

theorem run_retain {A : Type} {R : ℕ} {env : Scope A} {c : Prog A}
    {r s : Reg A} {n : ℕ} (h : Prog.Run env c r n s)
    (hc : Within R c) (hs : ∀ d ∈ env, Within R d) (extra : Reg A) :
    Prog.Run env c (retain R extra r) n (retain R extra s) := by
  induction h with
  | pass => exact .pass
  | @push env i x r =>
    rw [retain_update hc]
    simpa only [retain, ite_eq_left (show i < R from hc)] using
      (Prog.Run.push (Γ := env) (i := i) (x := x) (r := retain R extra r))
  | @pop env i r =>
    rw [retain_update hc]
    simpa only [retain, ite_eq_left (show i < R from hc)] using
      (Prog.Run.pop (Γ := env) (i := i) (r := retain R extra r))
  | @look env i f r n s child ih =>
    apply Prog.Run.look
    simpa only [retain, ite_eq_left hc.1] using ih (hc.2 _) hs
  | join _ _ left right => exact (left hc.1 hs).join (right hc.2 hs)
  | tie _ ih =>
    apply Prog.Run.tie
    apply ih hc
    intro d hd
    rcases List.mem_cons.mp hd with rfl | md
    · exact hc
    · exact hs d md
  | again look _ ih =>
    exact .again look (ih (hs _ (List.mem_of_getElem? look)) fun d hd => hs d (List.mem_of_mem_drop hd))

/-- A clock verified on every bounded background deck holds on all background
decks, including a deck whose unrelated registers have unbounded lengths. -/
theorem fits_of_bounded_decks (c : Cmd) (p q : Tree) (time : ℕ)
    (h : ∀ env r base, DeckCap base r → Fits env c (pile 0 p r) (pile 0 q r) time)
    (env : Env) (r : Deck) : Fits env c (pile 0 p r) (pile 0 q r) time := by
  classical
  have he : ∀ᶠ R in atTop, ∀ d ∈ env, Within R d := by
    induction env with
    | nil => simp
    | cons d env ih =>
      filter_upwards [RegisterSelect.within_eventually d, ih] with R hd he
      exact List.forall_mem_cons.mpr ⟨hd, he⟩
  obtain ⟨R, hR, hc, he⟩ := ((eventually_gt_atTop 0).and ((RegisterSelect.within_eventually c).and he)).exists
  let core : Deck := fun i => if i < R then r i else []
  let cap := (Finset.range R).sup (fun i => (letters r i).length)
  have bounded : DeckCap cap core := by
    intro i
    by_cases hi : i < R
    · simpa only [cap, letters, core, ite_eq_left hi] using
        (Finset.le_sup (f := fun i => (letters r i).length) (Finset.mem_range.mpr hi))
    · simp [letters, core, hi]
  obtain ⟨t, ht, run⟩ := h env core cap bounded
  have same (z : Tree) : retain R (letters r) (letters (pile 0 z core)) = letters (pile 0 z r) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [retain, hR, letters, core]
    · by_cases hr : i < R <;> simp [retain, letters, core, hr, pile_else 0 z _ i hi]
  exact ⟨t, ht, by simpa only [same] using run_retain run hc he (letters r)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for low packing around a generated middle permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommandLow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Loom
open IntegerMultiplication.Strip NearSquareRoot.Space CommonRegisters GeneratorSyntax
open PositionProgram

noncomputable section

theorem timeOfRuns {Y : Type} {c : Cmd} {t s : Y → ℕ} {src dst : Y → Tree}
    (h : EffectiveBoundedTask.Runs c t s src dst) : EffectiveTask.Runs c t src dst := by
  obtain ⟨C,run⟩ := h
  exact ⟨C,fun i => LoomRegisters.fits_of_bounded_decks c (src i) (dst i) (C*(t i+1))
    (fun env r b hb => (run i env r b hb).fits)⟩

theorem park {Y : Type} {c : Cmd} {t : Y → ℕ} {src dst : Y → Tree}
    (h : EffectiveTask.Runs c t src dst) (ruler : Y → Tree) :
    EffectiveTask.Runs (KernelEffectiveFamily.rightCmd c) (fun y => (ruler y).count + t y)
      (together ruler src) (together ruler dst) :=
  (
      Exists.intro (91 + Classical.choose h) fun (x : Y) (env : Env) (r : Deck) =>
        have h₁ :=
          fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) (ruler x) env (pile 0 (src x) r);
        have h₂ := Classical.choose_spec h x env (pile 1 (ruler x) r);
        have h₃ :=
          fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (ruler x) env (pile 0 (dst x) r);
        have h₄ := fits_pack (ruler x) (dst x) r 0 env;
        Fits.mono
          (fits_pair
            (Fits.join
              (Eq.mp
                (congrArg
                  (fun (_a : Deck) => Fits env (move 0 1 2) (pile 0 (ruler x) (pile 0 (src x) r)) _a (42 * (ruler x).count))
                  (pile_comm 1 (ruler x) r 0 (src x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                h₁)
              (Fits.join h₂
                (Fits.join
                  (Eq.mp
                    (congrArg
                      (fun (_a : Deck) =>
                        Fits env (move 1 0 2) _a (pile 0 (ruler x) (pile 0 (dst x) r)) (42 * (ruler x).count))
                      (pile_comm 1 (ruler x) r 0 (dst x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    h₃)
                  h₄))))
          (have H := (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 11 ≤ 91);
          Eq.mpr
            (id
              (congr
                (congrArg LE.le
                  (congrFun'
                    (congrArg HAdd.hAdd
                      (congrFun'
                        (congrArg HAdd.hAdd
                          (congrArg (HAdd.hAdd (42 * (ruler x).count))
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrFun'
                                  (congrArg HAdd.hAdd
                                    (Eq.trans (Nat.mul_add (Classical.choose h) (t x) 1)
                                      (congrArg (HAdd.hAdd (Classical.choose h * t x)) (Nat.mul_one (Classical.choose h)))))
                                  (42 * (ruler x).count + 1 + 2)))
                              2)))
                        2))
                    4))
                (Eq.trans (Nat.mul_add (91 + Classical.choose h) ((ruler x).count + t x) 1)
                  (congr
                    (congrArg HAdd.hAdd
                      (Eq.trans (Nat.mul_add (91 + Classical.choose h) (ruler x).count (t x))
                        (congr (congrArg HAdd.hAdd (Nat.add_mul 91 (Classical.choose h) (ruler x).count))
                          (Nat.add_mul 91 (Classical.choose h) (t x)))))
                    (Nat.mul_one (91 + Classical.choose h))))))
            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (ruler x).count + (Classical.choose h * t x + Classical.choose h + (42 * (ruler x).count + 1 + 2) + 2) + 2 + 4 ≤ 91 * (ruler x).count + Classical.choose h * (ruler x).count + (91 * t x + Classical.choose h * t x) + (91 + Classical.choose h)))))

end
end Controlled.PositionRows.RowCommandLow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaOps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing specified commands for a Walsh agenda -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.AgendaOps

open IntegerMultiplication Code Space EffectiveBoundedTask

variable {I : Type} {c d : Cmd} {t s t' s' : I → ℕ} {u v w : I → Tree}

theorem compose (h : EffectiveBoundedTask.Runs c t s u v) (g : EffectiveBoundedTask.Runs d t' s' v w) :
    EffectiveBoundedTask.Runs (c.join d) (fun i => t i+t' i) (fun i => max (s i) (s' i)) u w :=
  (
      Exists.intro (Classical.choose h + Classical.choose g + 2)
        fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
        let maxSpace := max (s i) (s' i);
        have s1 :=
          have u_1 := Nat.mul_le_mul_left (Classical.choose h) (Nat.succ_le_succ (le_max_left (s i) (s' i)));
          id
            (fun (u_2 : Classical.choose h * (s i + 1) ≤ Classical.choose h * (maxSpace + 1)) =>
              Eq.mpr
                (id
                  (congrArg (LE.le (Classical.choose h * (s i + 1) + 1))
                    (Eq.trans (Nat.add_mul (Classical.choose h + Classical.choose g) 2 (maxSpace + 1))
                      (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) (Classical.choose g) (maxSpace + 1)))
                        (Nat.two_mul (maxSpace + 1))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * (s i + 1) ≤ Classical.choose h * (maxSpace + 1) → Classical.choose h * (s i + 1) + 1 ≤ Classical.choose h * (maxSpace + 1) + Classical.choose g * (maxSpace + 1) + (maxSpace + 1 + (maxSpace + 1)))
                  u_2))
            u_1;
        have s2 :=
          have u_1 := Nat.mul_le_mul_left (Classical.choose g) (Nat.succ_le_succ (le_max_right (s i) (s' i)));
          id
            (fun (u_2 : Classical.choose g * (s' i + 1) ≤ Classical.choose g * (maxSpace + 1)) =>
              Eq.mpr
                (id
                  (congrArg (LE.le (Classical.choose g * (s' i + 1)))
                    (Eq.trans (Nat.add_mul (Classical.choose h + Classical.choose g) 2 (maxSpace + 1))
                      (congrFun' (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) (Classical.choose g) (maxSpace + 1)))
                        (2 * (maxSpace + 1))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose g * (s' i + 1) ≤ Classical.choose g * (maxSpace + 1) → Classical.choose g * (s' i + 1) ≤ Classical.choose h * (maxSpace + 1) + Classical.choose g * (maxSpace + 1) + 2 * (maxSpace + 1))
                  u_2))
            u_1;
        have first :=
          BoundedFits.mono (Classical.choose_spec h i env r base hr) le_rfl (Nat.add_le_add_left (Nat.le_of_lt s1) base)
            le_rfl;
        have second := BoundedFits.mono (Classical.choose_spec g i env r base hr) le_rfl (Nat.add_le_add_left s2 base) s2;
        BoundedFits.mono (BoundedFits.join first second s1)
          (Eq.mpr
            (id
              (congr
                (congrArg LE.le
                  (congrFun'
                    (congrArg HAdd.hAdd
                      (congr
                        (congrArg HAdd.hAdd
                          (Eq.trans (Nat.mul_add (Classical.choose h) (t i) 1)
                            (congrArg (HAdd.hAdd (Classical.choose h * t i)) (Nat.mul_one (Classical.choose h)))))
                        (Eq.trans (Nat.mul_add (Classical.choose g) (t' i) 1)
                          (congrArg (HAdd.hAdd (Classical.choose g * t' i)) (Nat.mul_one (Classical.choose g))))))
                    2))
                (Eq.trans (Nat.mul_add (Classical.choose h + Classical.choose g + 2) (t i + t' i) 1)
                  (congr
                    (congrArg HAdd.hAdd
                      (Eq.trans (Nat.mul_add (Classical.choose h + Classical.choose g + 2) (t i) (t' i))
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.add_mul (Classical.choose h + Classical.choose g) 2 (t i))
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) (Classical.choose g) (t i)))
                                (Nat.two_mul (t i)))))
                          (Eq.trans (Nat.add_mul (Classical.choose h + Classical.choose g) 2 (t' i))
                            (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) (Classical.choose g) (t' i)))
                              (Nat.two_mul (t' i)))))))
                    (Nat.mul_one (Classical.choose h + Classical.choose g + 2))))))
            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * t i + Classical.choose h + (Classical.choose g * t' i + Classical.choose g) + 2 ≤ Classical.choose h * t i + Classical.choose g * t i + (t i + t i) + (Classical.choose h * t' i + Classical.choose g * t' i + (t' i + t' i)) + (Classical.choose h + Classical.choose g + 2))))
          le_rfl le_rfl)

theorem conform {t' s' : I → ℕ} {u' v' : I → Tree} (h : EffectiveBoundedTask.Runs c t s u v)
    (ht : ∀ i, t i = t' i) (hs : ∀ i, s i = s' i)
    (hu : ∀ i, u i = u' i) (hv : ∀ i, v i = v' i) :
    EffectiveBoundedTask.Runs c t' s' u' v' := by
  simpa only [funext ht,funext hs,funext hu,funext hv] using h

end PhysicalWalsh.AgendaOps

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

theorem scatter_trans (p q : Equiv.Perm D) (v : D → V) :
    scatter (p.trans q) v = scatter q (scatter p v) := rfl

theorem scatter_from (stage : S → Equiv.Perm D) (xs : List S) (p : Equiv.Perm D) (v : D → V) :
    scatter (xs.foldl (fun z s => z.trans (stage s)) p) v =
      xs.foldl (fun h s => scatter (stage s) h) (scatter p v) := by
  induction xs generalizing p with
  | nil => rfl
  | cons s t ih => exact ih _

theorem scatter_all (stage : S → Equiv.Perm D) (xs : List S) (v : D → V) :
    scatter (before xs stage xs.length) v = xs.foldl (fun h s => scatter (stage s) h) v := by
  simp only [before,List.take_length]
  exact scatter_from stage xs _ v

end PermutationSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform compilation of indexed sweeps with physical workspace bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask.Runs

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters Space PermutationSweep Benes
open IntegerMultiplication.Prog
open IntegerMultiplication.Code.Task (forest foldCost sweepBody)

theorem explicit_conform {I : Type*} {c : Cmd} {t s t' s' : I → ℕ} {u v u' v' : I → Tree}
    (h : Runs c t s u v) (ht : ∀ i, t i = t' i) (hs : ∀ i, s i = s' i)
    (hu : ∀ i, u i = u' i) (hv : ∀ i, v i = v' i) : Runs c t' s' u' v' := by
  simpa only [funext ht, funext hs, funext hu, funext hv] using h

theorem explicit_mono {I : Type*} {c : Cmd} {t s t' s' : I → ℕ} {u v : I → Tree}
    (h : Runs c t s u v) (ht : ∀ i, t i ≤ t' i) (hs : ∀ i, s i ≤ s' i) : Runs c t' s' u v :=
  explicit_bound h 1 1 (fun i => by simpa using ht i) (fun i => by simpa using hs i)

theorem explicit_on {I J : Type*} {c : Cmd} {t s : I → ℕ} {u v : I → Tree}
    (h : Runs c t s u v) (f : J → I) :
    Runs c (fun j => t (f j)) (fun j => s (f j)) (fun j => u (f j)) (fun j => v (f j)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun j => h (f j)⟩

theorem forest_range_suffix (f : ℕ → Tree) (j n : ℕ) :
    (forest f (List.range' j n)).count ≤ (forest f (List.range (j+n))).count := by
  have eq : List.range (j+n) = List.range j ++ List.range' j n := by
    simp only [List.range_eq_range']
    simpa only [Nat.zero_add] using
      (List.range'_append_1 (s := 0) (m := j) (n := n)).symm
  rw [eq, Task.forest_count, Task.forest_count, costSum_cat, List.length_append]
  omega

/-- `Space.BoundedTask.indexedPasses` for the command that it builds. -/
theorem explicit_indexedPasses {I : Type*} {cmd : Cmd} (d : I → ℕ) (table state : I → ℕ → Tree)
    (cost space : I → ℕ → ℕ) (volume : I → ℕ)
    (step : Runs cmd (fun x : (i : I) × Fin (d i) => cost x.1 x.2.val)
      (fun x => space x.1 x.2.val)
      (fun x => .fork (table x.1 x.2.val) (state x.1 x.2.val))
      (fun x => state x.1 (x.2.val + 1)))
    (hforest : ∀ i, (forest (table i) (List.range (d i))).count ≤ volume i)
    (hstate : ∀ i j, j ≤ d i → (state i j).count ≤ volume i)
    (hspace : ∀ i j, j < d i → space i j ≤ volume i) :
    Runs (RegisterTagFold.command cmd) (fun i => (∑ j ∈ Finset.range (d i), (cost i j + (table i j).count + 1)) + 1)
      volume (fun i => .fork (forest (table i) (List.range (d i))) (state i 0))
      (fun i => state i (d i)) := by
  obtain ⟨C, H⟩ := step
  let m := sweepBody cmd
  refine ⟨120+C, ?_⟩
  intro i E r base hr
  change BoundedFits E (splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie m))) _ _ _ _ _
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

/-- `Space.BoundedTask.indexedSweep` for the command that it builds. -/
theorem explicit_indexedSweep {I : Type*} {cmd : Cmd} (d : I → ℕ) (table state : I → ℕ → Tree)
    (a V work : I → ℕ)
    (step : Runs cmd (fun x : (i : I) × Fin (d i) => a x.1)
      (fun x => work x.1)
      (fun x => .fork (table x.1 x.2.val) (state x.1 x.2.val))
      (fun x => state x.1 (x.2.val+1)))
    (hforest : ∀ i, (forest (table i) (List.range (d i))).count ≤ V i)
    (hstate : ∀ i j, j ≤ d i → (state i j).count ≤ V i) :
    Runs (RegisterTagFold.command cmd) (fun i => d i * a i + V i) (fun i => V i + work i)
      (fun i => .fork (forest (table i) (List.range (d i))) (state i 0))
      (fun i => state i (d i)) := by
  have passes := explicit_indexedPasses d table state (fun i _ => a i) (fun i _ => work i)
    (fun i => V i + work i) step
    (fun i => (hforest i).trans (Nat.le_add_right ..))
    (fun i j h => (hstate i j h).trans (Nat.le_add_right ..))
    (fun i _ _ => Nat.le_add_left ..)
  apply explicit_mono passes _ (fun _ => le_rfl)
  intro i
  have vol := hforest i
  rw [Task.forest_count, List.length_range] at vol
  have sums : (∑ j ∈ Finset.range (d i), (table i j).count) =
      costSum (fun j => (table i j).count) (List.range (d i)) := rfl
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul,
    Nat.mul_one, sums]
  omega

theorem forest_range {S : Type*} [Inhabited S] (xs : List S) (key : S → Tree) :
    Task.forest (fun j => key (xs.getD j default)) (List.range xs.length) = Task.forest key xs := by
  rw [← Task.forest_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.getElem?_eq_getElem hk]

/-- `PermutationSweep.run` for the command that it builds. -/
theorem explicit_run {X : Type*} {Address Payload : X → Type*} {Stage : Type*} [Inhabited Stage]
    {cmd : Cmd} (jobs : X → List Stage) (stage : (x : X) → Stage → Equiv.Perm (Address x))
    (key : X → Stage → Tree) (array : (x : X) → (Address x → Payload x) → Tree)
    (input : (x : X) → Address x → Payload x) (tick volume work : X → ℕ)
    (step : Runs cmd
      (fun z : (x : X) × {a // a ∈ jobs x} × Equiv.Perm (Address x) => tick z.1)
      (fun z => work z.1)
      (fun z => .fork (key z.1 z.2.1) (array z.1 (scatter z.2.2 (input z.1))))
      (fun z => array z.1 (scatter (stage z.1 z.2.1) (scatter z.2.2 (input z.1)))))
    (directoryFits : ∀ x, (Task.forest (key x) (jobs x)).count ≤ volume x)
    (arrayFits : ∀ x (p : Equiv.Perm (Address x)), (array x (scatter p (input x))).count ≤ volume x) :
    Runs (RegisterTagFold.command cmd) (fun x => (jobs x).length * tick x + volume x) (fun x => volume x + work x)
      (fun x => .fork (Task.forest (key x) (jobs x)) (array x (input x)))
      (fun x => array x ((jobs x).foldl (fun v s => scatter (stage x s) v) (input x))) := by
  let table x j := key x ((jobs x).getD j default)
  let state x j := array x (scatter (before (jobs x) (stage x) j) (input x))
  let index (z : (x : X) × Fin (jobs x).length) :
      (x : X) × {a // a ∈ jobs x} × Equiv.Perm (Address x) :=
    ⟨z.1, ⟨(jobs z.1)[z.2.val],List.getElem_mem _⟩,before (jobs z.1) (stage z.1) z.2.val⟩
  have next := explicit_conform (explicit_on step index) (t' := fun z => tick z.1) (s' := fun z => work z.1)
    (u' := fun z : (x : X) × Fin (jobs x).length => .fork (table z.1 z.2.val) (state z.1 z.2.val))
    (v' := fun z : (x : X) × Fin (jobs x).length => state z.1 (z.2.val+1))
    (fun _ => rfl) (fun _ => rfl)
    (fun z => by simp [table,state,index])
    (fun z => by simp [state,index,before_succ _ _ _ z.2.isLt,scatter_trans])
  have exec := explicit_indexedSweep (fun x => (jobs x).length) table state tick volume work next
    (fun x => by simpa only [table,forest_range] using directoryFits x)
    (fun x j _ => arrayFits x _)
  exact explicit_conform exec (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      rw [show Task.forest (table x) (List.range (jobs x).length) = Task.forest (key x) (jobs x) from
        forest_range (jobs x) (key x)]
      rfl)
    (fun x => congrArg (array x) (scatter_all (stage x) (jobs x) (input x)))

end EffectiveBoundedTask.Runs

namespace EffectiveBoundedTask

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space

namespace Family

variable {P : Type} [Primcodable P] {X Y : P → Type}

/-- Wrap the emitted step in P192's table sweep. Its three register names can be
reused by the step because the run contract protects each ambient register suffix. -/
theorem sweep {a b : ∀ p, X p → ℕ} {u v : ∀ p, X p → Tree}
    {t s : ∀ p, Y p → ℕ} {input output : ∀ p, Y p → Tree}
    (step : Family a b u v)
    (run : ∀ p c, Runs c (a p) (b p) (u p) (v p) →
      Runs (RegisterTagFold.command c) (t p) (s p) (input p) (output p)) :
    Family t s input output := by
  obtain ⟨c,R,eff,_,h⟩ := step
  refine ⟨fun p => RegisterTagFold.command (c p), max 3 R, RegisterTagFold.effective eff, by omega,
    fun p => ⟨RegisterTagFold.within (le_max_left ..) _ ?_,run p _ (h p).2⟩⟩
  exact RegisterSelect.within_mono (le_max_right ..) _ (h p).1

variable (d : ∀ p, X p → ℕ) (table state : ∀ p, X p → ℕ → Tree)

/-- Constant-clock passes pay for the full directory only once, with workspace
bounded by the directory/state volume plus one copy of the step's scratch. -/
theorem indexedSweep (a volume work : ∀ p, X p → ℕ)
    (step : Family (fun p (z : (x : X p) × Fin (d p x)) => a p z.1)
      (fun p z => work p z.1)
      (fun p z => .fork (table p z.1 z.2.val) (state p z.1 z.2.val))
      (fun p z => state p z.1 (z.2.val+1)))
    (hforest : ∀ p x, (Task.forest (table p x) (List.range (d p x))).count ≤ volume p x)
    (hstate : ∀ p x j, j ≤ d p x → (state p x j).count ≤ volume p x) :
    Family (fun p x => d p x * a p x + volume p x) (fun p x => volume p x + work p x)
      (fun p x => .fork (Task.forest (table p x) (List.range (d p x))) (state p x 0))
      (fun p x => state p x (d p x)) := by
  apply step.sweep
  intro p c contract
  exact EffectiveBoundedTask.Runs.explicit_indexedSweep (d p) (table p) (state p) (a p) (volume p)
    (work p) contract (hforest p) (hstate p)

end Family
end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandScan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The register program for the high-row scan

Only the current row is active. The emitted sweep carries the reversed output
prefix on a parked deck, and restores the original row order in one final pass.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommandScan
open IntegerMultiplication Code Strip CommonRegisters GeneratorSyntax NearSquareRoot.Space
open Code.Task (forest)
open Filter

noncomputable def reverseCmd : Cmd := RegisterTagFold.seed.join (RegisterTagFold.command .pass)

noncomputable def scanCmd (row : Cmd) : Cmd :=
  (RegisterTagFold.seed.join (RegisterTagFold.command (KernelEffectiveFamily.leftCmd row))).join reverseCmd

theorem effective {P : Type} [Primcodable P] {row : P → Cmd} (h : Effective ltr row) :
    Effective ltr (fun p => scanCmd (row p)) :=
  ((effective_const _ _).join (RegisterTagFold.effective (KernelEffectiveFamily.effective_left h))).join
    (effective_const _ _)

theorem within : ∀ᶠ R : ℕ in atTop, ∀ c, Within R c → Within R (scanCmd c) := by
  filter_upwards [RegisterSelect.within_eventually RegisterTagFold.seed,
    RegisterSelect.within_eventually reverseCmd,eventually_ge_atTop 3] with R hs hr hR
  intro c hc
  exact ⟨⟨hs,RegisterTagFold.within hR _ (KernelEffectiveFamily.within_left (by omega) hc)⟩,hr⟩

theorem reversedPrefix_count (output : ℕ → Tree) {a b : ℕ} (h : a ≤ b) :
    (forest output (List.range a).reverse).count ≤ (forest output (List.range b)).count := by
  rw [show b = a+(b-a) from by omega, List.range_add, Task.forest_count, Task.forest_count,
    List.length_reverse, List.length_append, costSum_cat]
  simp only [costSum, List.map_reverse, List.sum_reverse]
  omega

theorem reverse_runs {A : Type} (p : A → Tree) :
    EffectiveTask.Runs reverseCmd (fun x : List A => (forest p x).count) (forest p)
      (fun x => forest p x.reverse) := by
  have start : EffectiveTask.Runs RegisterTagFold.seed (fun l : List A => (forest p l).count) (forest p)
      (fun l : List A => .fork (forest p l) (forest p ([] : List A))) :=
    RegisterTagFold.seed_runs.on (forest p)
  have step : EffectiveTask.Runs .pass (fun _ : A × List A => 0)
      (fun u => .fork (p u.1) (forest p u.2)) (fun u => forest p (u.1 :: u.2)) :=
    ⟨1, fun u env r => (Fits.pass _).mono (by omega)⟩
  have scan := RegisterTagFold.run (A := A) (S := List A) p (forest p) (fun l a => a :: l) .pass step
  have hf : ∀ (x z : List A), x.foldl (fun l a => a :: l) z = x.reverse ++ z := by
    intro x; induction x with
    | nil => simp
    | cons x l ih => intro z; simp [ih]
  have both := start.comp (scan.on fun l : List A => (l, ([] : List A)))
  exact (both.conform (fun _ => rfl) (fun _ => rfl) (fun x => by simp [hf])).bound 2 (fun x => by
    change (forest p x).count + (forest p x).count + 1 ≤ _
    omega)

theorem physicalRows_run {X : Type} {cmd : Cmd} (rows volume : X → ℕ) (input output : X → ℕ → Tree)
    (cost : X → ℕ → ℕ)
    (step : EffectiveTask.Runs cmd (fun x : (i : X) × Fin (rows i) => cost x.1 x.2.val)
      (fun x => input x.1 x.2.val) (fun x => output x.1 x.2.val))
    (streamIn : ∀ x, (forest (input x) (List.range (rows x))).count ≤ volume x)
    (streamOut : ∀ x, (forest (output x) (List.range (rows x))).count ≤ volume x)
    (rowRoom : ∀ x j, j < rows x → (input x j).count + cost x j ≤ volume x) :
    EffectiveBoundedTask.Runs (scanCmd cmd) (fun x => (∑ j ∈ Finset.range (rows x), (cost x j + (input x j).count + 1)) +
        2 * volume x + 2)
      (fun x => 2 * volume x + 3)
      (fun x => forest (input x) (List.range (rows x)))
      (fun x => forest (output x) (List.range (rows x))) := by
  let src := fun x => forest (input x) (List.range (rows x))
  let st := fun x j => forest (output x) (List.range j).reverse
  have start := EffectiveBoundedTask.Runs.of_time (RegisterTagFold.seed_runs.on src)
  have localStep := EffectiveBoundedTask.Runs.explicit_left
    (EffectiveBoundedTask.Runs.of_time step) fun x => st x.1 x.2.val
  let mem := fun x j => (input x j).count + cost x j + (st x j).count
  have pass := EffectiveBoundedTask.Runs.explicit_indexedPasses rows input st cost mem (fun x => 2 * volume x)
    (EffectiveBoundedTask.Runs.explicit_conform localStep
      (t' := fun x : (i : X) × Fin (rows i) => cost x.1 x.2.val)
      (s' := fun x : (i : X) × Fin (rows i) => mem x.1 x.2.val)
      (u' := fun x : (i : X) × Fin (rows i) => .fork (input x.1 x.2.val) (st x.1 x.2.val))
      (v' := fun x : (i : X) × Fin (rows i) => st x.1 (x.2.val+1))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => by
      simp [st, List.range_succ]))
    (fun x => by have := streamIn x; omega)
    (fun x j hj => by have := (reversedPrefix_count (output x) hj).trans (streamOut x); dsimp [st]; omega)
    (fun x j hj => by
      have hp := (reversedPrefix_count (output x) hj.le).trans (streamOut x)
      have hr := rowRoom x j hj
      dsimp [mem, st]
      omega)
  have restore := EffectiveBoundedTask.Runs.of_time ((reverse_runs (id : Tree → Tree)).on fun x : X =>
    ((List.range (rows x)).reverse).map (output x))
  have reorder : EffectiveBoundedTask.Runs reverseCmd (fun x => (st x (rows x)).count)
      (fun x => (st x (rows x)).count + (st x (rows x)).count)
      (fun x => st x (rows x)) (fun x => forest (output x) (List.range (rows x))) :=
    EffectiveBoundedTask.Runs.explicit_conform restore (fun x => by simp only [Function.comp_apply, st, Task.forest_map, id_eq]) (fun x => by simp only [Function.comp_apply, st, Task.forest_map, id_eq])
      (fun x => by simp only [Function.comp_apply, st, Task.forest_map, id_eq]) (fun x => by simp only [Function.comp_apply, ← List.map_reverse, List.reverse_reverse, Task.forest_map, id_eq])
  have all := EffectiveBoundedTask.Runs.explicit_compose
    (EffectiveBoundedTask.Runs.explicit_compose start pass) reorder
  unfold scanCmd
  apply EffectiveBoundedTask.Runs.explicit_mono all
  · intro x
    have hi := streamIn x
    have ho := (reversedPrefix_count (output x) (le_refl (rows x))).trans (streamOut x)
    simp only [Function.comp_apply, id_eq, src, st, Tree.count]
    omega
  · intro x
    have hi := streamIn x
    have ho := (reversedPrefix_count (output x) (le_refl (rows x))).trans (streamOut x)
    simp only [Function.comp_apply, id_eq, src, st, Tree.count]
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3500 in
theorem execute {X : Type} (row : Cmd) (rows volume : X → ℕ) (input output : X → ℕ → Tree)
    (cost : X → ℕ → ℕ)
    (step : EffectiveTask.Runs row (fun z : (x : X) × Fin (rows x) => cost z.1 z.2.val)
      (fun z => input z.1 z.2.val) (fun z => output z.1 z.2.val))
    (streamIn : ∀ x, (forest (input x) (List.range (rows x))).count ≤ volume x)
    (streamOut : ∀ x, (forest (output x) (List.range (rows x))).count ≤ volume x)
    (room : ∀ x j, j < rows x → (input x j).count + cost x j ≤ volume x) :
    EffectiveBoundedTask.Runs (scanCmd row)
      (fun x => (∑ j ∈ Finset.range (rows x), (cost x j + (input x j).count + 1)) + 2*volume x+2)
      (fun x => 2*volume x+3) (fun x => forest (input x) (List.range (rows x)))
      (fun x => forest (output x) (List.range (rows x))) :=
  physicalRows_run rows volume input output cost step streamIn streamOut room

noncomputable def entry {A : Type} (s : Series A) (f : A → Tree) (n : ℕ) :=
  if h : n < s.count then f (s.follow ⟨n,h⟩) else .atom false

theorem forest_cost (f : ℕ → Tree) (n : ℕ) :
    (forest f (List.range n)).count = (∑ j ∈ Finset.range n, ((f j).count + 1))+1 := by
  induction n with
  | zero => simp [Task.forest_nil,Tree.count]
  | succ n ih =>
    rw [Task.forest_count,List.range_succ,List.length_append,costSum_cat,List.length_range,
      List.length_cons,List.length_nil,costSum_cons,costSum_nil,Finset.sum_range_succ]
    rw [Task.forest_count,List.length_range] at ih
    omega

end Controlled.PositionRows.RowCommandScan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wrapping a generated table command in a linear-space row scan

The high-prefix packet preparation and the low-field shims are fixed commands.
The row callback is the only part of the resulting source file that depends on
the candidate. Its clock may use a candidate-dependent polynomial slack degree.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommand
open IntegerMultiplication Code Adic Strip Loom PositionProgram
open CommonRegisters GeneratorSyntax Filter
open NearSquareRoot.Space

noncomputable section

theorem cut_mono {a b k l : ℕ} (h : a ≤ b) (fit : payloadBits b k ≤ l) :
    payloadBits a k ≤ l := (Nat.mul_le_mul_right _ h).trans fit

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectLink
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-command contracts for linking generated scale operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily

/-- The witness is kept fixed when changing budgets, joining stages, or
parking a sibling tree. -/
noncomputable abbrev TimedAt {I : Type} (c : Cmd) (a : I → ℕ) (src dst : I → Tree) :=
  EffectiveTask.Runs c a src dst

namespace TimedAt
variable {I J : Type} {c d : Cmd} {a b : I → ℕ} {p q s : I → Tree}

theorem on (hc : TimedAt c a p q) (j : J → I) : TimedAt c (a ∘ j) (p ∘ j) (q ∘ j) :=
  EffectiveTask.Runs.on hc j

theorem bound (hc : TimedAt c a p q) (k : ℕ) (hk : ∀ i, a i+1 ≤ k*(b i+1)) :
    TimedAt c b p q := EffectiveTask.Runs.bound hc k hk

theorem join (hc : TimedAt c a p q) (hd : TimedAt d b q s) :
    TimedAt (c.join d) (fun i => a i+b i) p s := EffectiveTask.Runs.comp hc hd

theorem left (hc : TimedAt c a p q) (sib : I → Tree) :
    TimedAt (leftCmd c) a (fun i => .fork (p i) (sib i)) (fun i => .fork (q i) (sib i)) := by
  obtain ⟨C,h⟩ := hc
  refine ⟨C+7, fun i env r => (fits_pair ((h i env (pile 0 (sib i) r)).join
    (fits_pack (q i) (sib i) r 0 env))).mono ?_⟩
  rw [Nat.add_mul]
  omega

end TimedAt
end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandWidths
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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
open NearSquareRoot.GeneratorSyntax NearSquareRoot.CommonRegisters NearSquareRoot.KernelEffectiveFamily
open NearSquareRoot.EffectiveBoundedTask

noncomputable section

theorem composedFile {J P : Type} [Primcodable J] [Primcodable P]
    (emit : J → Cmd) (he : Effective ltr emit) (q : P → J) (hq : Computable q) :
    Effective ltr (fun p => emit (q p)) :=
  Computable.comp (f := fun j => file ltr (emit j)) (g := q) he hq

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandLarge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform large-width runs for explicit reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
open IntegerMultiplication.Adic PositionProgram PositionRows EffectiveBoundedTask Filter
noncomputable section

theorem overhead {ρ : ℝ} (hρ : 0 ≤ ρ) (a b k : ℕ) :
    payloadBits a k+payloadBits b k+1+(positionFactor ρ k+1) ≤ (a+b+5)*(positionFactor ρ k+1) := by
  have rate := positionFactor_pays (ρ := ρ) hρ (le_refl k)
  have e : positionRate ρ k ≤ positionFactor ρ k+1 := by have := one_le_positionRate hρ k; linarith
  exact_mod_cast (reserve_clock hρ a b k).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (a+b+5)))

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInputRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing CRT substitution rows

The two consecutive axis lists are in ascending axis order. Each descriptor
holds a width and a modulus. A control contributes its decoded coordinate to
the substitution system, and each target starts with the unary value zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

/-- The two descriptor lists, control values, and triangular coefficient lists. -/
noncomputable abbrev RowInput :=
  List (Tally × Tally) × List (Tally × Tally) × List Tally × List (List Tally)

noncomputable def starts (p : RowInput) : List (Tally × Tally) :=
  zipFair [] [] ((p.1 ++ p.2.1).map Prod.snd,
    p.2.2.1 ++ p.2.1.map (fun _ => ([] : Tally)))

/-- Align the initial residues with their coefficient queues. -/
noncomputable def rawRows (p : RowInput) : List (Tally × Tally × List Tally) :=
  lock (fun s => (s.1.1, s.1.2, s.2)) ([], []) [] (starts p, p.2.2.2)

theorem starts_easy : Easy starts := by
  apply Easy.compose _ (easy_zip [] [])
  fun_prop

theorem rawRows_easy : Easy rawRows := by
  apply Easy.compose (starts_easy.pair (by fun_prop))
    (easy_lock _ (by fun_prop) ([], []) [])

theorem rawRows_poly : Poly rawRows := rawRows_easy.poly

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parsing the control setting for a triangular CRT table

Each axis descriptor contains a bit width and an actual modulus, both in
unary. A control setting concatenates MSF fields in decreasing axis order.
The polynomial-time parser splits these fields, bounds every decoded tally by
its modulus, and reports whether all fields are occupied. All program bounds
include the cost of constructing the unary coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev ParseState := List Bool × Bool × List Tally

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableElimination
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Forward substitution for a CRT control setting

A row holds one modulus, its current residue, and the coefficients for
unprocessed control digits. Removing one pivot subtracts that digit's
contribution from every later row. Right-child rows start with residue zero,
so their final residues give the negative rotation offsets.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

noncomputable def residualStep (q : Tally × Tally × Tally × Tally) : Tally :=
  let (v, c, t, a) := q
  tally ((v.length % a.length + a.length - (c.length * t.length) % a.length) % a.length)

theorem tail_easy {X : Type} [Codec X] : Easy (List.tail (α := X)) := by
  have h : List.tail (α := X) = (fun xs => List.casesOn (motive := fun _ => List X)
    xs [] fun _ rest => rest) := by funext xs; cases xs <;> rfl
  rw [h]
  exact Easy.listCase [] Easy.snd

theorem tail_size_le {X : Type} [Codec X] (xs : List X) :
    size xs.tail ≤ size xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp; omega

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableSemantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of CRT table elimination

The residual of a control row is its decoded digit plus contributions from the
still-pending columns. The first residual is the pivot. Eliminating the column
subtracts the same pivot times each row's own coefficient, modulo that row's
modulus. Target rows initialized at zero then contain the negative offsets.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- Dot product of an initial segment of recovered digits with a row of
mixed-radix coefficients. Missing coefficients are zero. -/
noncomputable def rowDot : List Tally → List Tally → ℕ
  | [], _ => 0
  | x :: xs, cs => x.length * (cs.headD []).length + rowDot xs cs.tail

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedAddress
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete CRT address as external coordinates and target word fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

noncomputable abbrev Packed {d : ℕ} (a w : Fin d → ℕ) (n : ℕ) :=
  Benes.PackedAddress (ExternalValues a w n) (fun b : TargetIndex d n => w (targetAxis d n b))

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

theorem fitsBox {k l : ℕ} {box : List (ℕ × ℕ)} (h : BoxShape.Valid k l box)
    (g : Fin box.length) : BoxFin.modulus box g ≤ 2 ^ axisWidth box g :=
  (h.axisBounds _ (List.get_mem box g)).2.2.2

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

open Finset SynchronizedBlocks
variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)

include hb in
theorem offset_add_width_le (i : Fin box.length) : offset i + (box.get i).1 ≤ k := by
  rw [offset_add_width]
  exact (sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
    ((Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum)

/-- The designated physical position of a block in the original binary address. -/
noncomputable def selectedPosition (j : Fin (box.length / 4)) : Fin k :=
  let i := axis j (firstAxis j)
  ⟨offset i + ((box.get i).1 - 1), by
    have := offset_add_width_le hb i
    have := (hb.axisBounds _ (List.get_mem box i)).1
    omega⟩

variable [∀ i, NeZero (modulus box i)]

/-- A bit in any local axis field equals its corresponding bit in the linear tape address. -/
theorem testBit_field (x : (i : Fin box.length) → Axis (modulus box i) (padding box i)) (i : Fin box.length)
    {q : ℕ} (hq : q < (box.get i).1) :
    (field hb i (x i)).val.testBit q = (recordIndex hb x).val.testBit (offset i + q) := by
  have h := extract_field hb (recordIndex hb x) i
  rw [Equiv.symm_apply_apply] at h
  rw [h, Nat.testBit_mod_two_pow, decide_eq_true hq, Bool.true_and, Nat.testBit_div_two_pow,
    Nat.add_comm]

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNumericPorts
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)

include hb in
/-- Complementing the MSF prefix position gives the LSF bit position of
the same port in the global record number. -/
theorem fieldPosition_lsb (b : Fin box.length) (i : Fin (axisWidth box b)) :
    k-1-fieldPosition (axisWidth box) (List.finRange box.length) b i =
      BoxFin.offset b + (axisWidth box b-1-i.val) := by
  let xs := List.finRange box.length
  let w := axisWidth box
  let pre := xs.take b.val
  let post := xs.drop (b.val+1)
  have hbnd : b.val < xs.length := by simp [xs]
  have hget : xs[b.val] = b := by simp [xs, List.getElem_finRange]
  have split : pre ++ b::post = xs := by
    change xs.take b.val ++ b::xs.drop (b.val+1) = xs
    simpa only [List.drop_eq_getElem_cons hbnd, hget] using List.take_append_drop b.val xs
  have hn : (pre ++ b::post).Nodup := by rw [split]; exact List.nodup_finRange _
  have hnd := (List.nodup_append.mp hn).2.1
  have hpost : b ∉ post.reverse := by simpa using (List.nodup_cons.mp hnd).1
  have hoff : fieldOffset w xs.reverse b = (post.map w).sum := by
    calc
      _ = fieldOffset w (post.reverse ++ b :: pre.reverse) b := by
        conv_lhs => rw [← split]
        simp
      _ = _ := by simpa [List.map_reverse] using before_field w b post.reverse pre.reverse hpost
  have hpre : (pre.map w).sum = BoxFin.offset b := by
    change ((xs.take b.val).map w).sum = _
    rw [List.map_take, show xs.map w = List.ofFn w from List.ofFn_eq_map.symm,
      ← Fin.ofFn_take_eq_take_ofFn b.isLt.le, List.sum_ofFn]
    rfl
  have hsum : (xs.map w).sum = k := by
    rw [show xs.map w = List.ofFn w from List.ofFn_eq_map.symm, List.sum_ofFn]
    exact (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum
  rw [← split, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hpre] at hsum
  change k-1-(fieldOffset w xs.reverse b + i.val) = BoxFin.offset b + (w b-1-i.val)
  rw [hoff]
  have hi : i.val < w b := i.isLt
  omega

include hb in
theorem portFits (b : Fin box.length) : BoxFin.modulus box b ≤ 2 ^ axisWidth box b :=
  (hb.axisBounds _ (List.get_mem box b)).2.2.2

variable [∀ g, NeZero (BoxFin.modulus box g)]

/-- The residue-first rank used by a CRT word equals the field rank of
the padded tape serializer, also on padding addresses. -/
theorem axisNumber_boxField (b : Fin box.length)
    (z : AxisValue (BoxFin.modulus box) (axisWidth box) b) :
    axisNumber (portFits hb b) z = BoxFin.field hb b z := by
  apply Fin.ext
  cases z with
  | inl r =>
    change r.val = ((ZMod.finEquiv _).symm r).val
    simpa using finEquiv_val ((ZMod.finEquiv _).symm r)
  | inr q => rfl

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

open Finset SynchronizedBlocks ShortFourier

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)

variable [∀ i, NeZero (modulus box i)]

/-- Flat normalized Walsh matrix on an arbitrary selected set of binary tape-address bits. -/
noncomputable def flatWalsh (bits : Finset (Fin k)) : Matrix (Fin (2^k)) (Fin (2^k)) ℂ :=
  by
    classical
    exact Matrix.of (fun x y => if offBits bits x y then
      (SynchronizedPair.w : ℂ)^bits.card * (-1)^physicalOverlap bits x y else 0)

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPackedPermutation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effect of the grouped Beneš execution on the original register array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Matrix SynchronizedBlocks ShortFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (hd : 4 ≤ box.length)

/-- Row destination is the source read by the tensor-stage permutation matrix. -/
noncomputable def permutationSource (p : ∀ j, Equiv.Perm (BlockAddress (BoxAxis box) j)) : Equiv.Perm (Fin (2^k)) :=
  let e := (recordIndex hb).symm.trans (regroup hd _)
  e.trans ((Equiv.piCongrRight p).trans e.symm)

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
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

/-- Encode a nonnegative dyadic value by its integer numerator, without another rounding. -/
noncomputable def encodeNumerator (w a : ℕ) : Dusk.Grain w :=
  Grid.wrapMap w (⟨a, 0⟩ : Grid.Cell)

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- The scaled square-root numerator as a polynomial-time setup program on encoded
little-endian bit words. Its input is the unary fractional precision and the
binary box size; its output has exactly their combined length plus one. -/
noncomputable def sqrtNumeratorWord (x : Tally × Word) : Word :=
  resize (() :: (x.1 ++ ruler x.2), Carry.rescue (shift (x.1, shift x)))

theorem sqrtNumeratorWord_poly : Poly sqrtNumeratorWord := by
  have hshift : Easy (fun x : Tally × Word => shift (x.1, shift x)) := by fun_prop
  have hwidth : Easy (fun x : Tally × Word => () :: (x.1 ++ ruler x.2)) := by fun_prop
  exact (hwidth.poly.pair (hshift.poly.compose Carry.rescuePoly)).compose
    ((easy_resize Easy.identity).poly)

theorem sqrtNumeratorWord_spec (t : Tally) (s : Word) :
    (sqrtNumeratorWord (t, s)).length = t.length + s.length + 1 ∧
    value (sqrtNumeratorWord (t, s)) = sqrtNumerator (value s) t.length := by
  let width := t.length + s.length + 1
  have hw : tally width = () :: (t ++ ruler s) := by
    convert recover_tally (() :: (t ++ ruler s)) using 1
    all_goals try with_reducible_and_instances rfl
    simp [width]
  change (resize (() :: (t ++ ruler s), _)).length = width ∧
    value (resize (() :: (t ++ ruler s), _)) = _
  rw [← hw]
  change (sized width _).length = _ ∧ value (sized width _) = _
  refine ⟨sized_length .., ?_⟩
  rw [sized_low, Carry.rescued, shift_value, shift_value]
  have h : 2 ^ t.length * (2 ^ t.length * value s) =
      value s * (2 ^ t.length) ^ 2 := by ring
  rw [h]
  exact Nat.mod_eq_of_lt (sqrtNumerator_lt_pow _ (value_lt s).le)

/-- Encode a nonnegative binary word as a fixed-width complex register with zero
imaginary part. The first argument is the unary component-width parameter. -/
noncomputable def encodeNumeratorWord (x : Tally × Word) : Dusk.Pair :=
  (Dusk.plan (() :: x.1, x.2), Dusk.plan (() :: x.1, []))

theorem encodeNumeratorWord_easy : Easy encodeNumeratorWord := by
  have width : Easy (fun x : Tally × Word => () :: x.1) := by fun_prop
  exact ((width.pair Easy.snd).compose Dusk.planned).pair
    ((width.pair (Easy.const ([] : Word))).compose Dusk.planned)

theorem encodeNumeratorWord_spec (t : Tally) (s : Word) (h : value s < 2 ^ t.length) :
    encodeNumeratorWord (t,s) =
      Dusk.mark (⟨(value s : Dusk.day t.length), 0⟩ : Dusk.Grain t.length) := by
  have width : (() :: t).length = t.length + 1 := rfl
  have hperiod : value s < 2 * Dusk.period t.length := by
    have h1 := Dusk.period_s t.length
    rw [pow_succ] at h1
    omega
  have zero : value [] < 2 * Dusk.period t.length := by
    have := Dusk.certain t.length
    simp only [value_nil]
    omega
  simp [encodeNumeratorWord, Dusk.mark, Dusk.plan_lt width s hperiod, Dusk.plan_lt width [] zero]

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionInvSqrtWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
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

/-- Unary precision and binary positive axis length produce a little-endian
numerator padded to exactly `p+1` bits. Division by zero produces zero. -/
noncomputable def invSqrtNumeratorWord (x : Tally × Word) : Word :=
  resize (() :: x.1, (Carry.nat_div (sqrtNumeratorWord x, x.2)).1)

theorem invSqrtNumeratorWord_poly : Poly invSqrtNumeratorWord := by
  have hd : Poly (fun x : Tally × Word => (Carry.nat_div (sqrtNumeratorWord x, x.2)).1) :=
    (sqrtNumeratorWord_poly.pair (show Poly (fun x : Tally × Word => x.2) by fun_prop)).compose
      Carry.polyND.fstCompose
  have ht : Easy (fun x : Tally × Word => () :: x.1) := by fun_prop
  exact (ht.poly.pair hd).compose ((easy_resize Easy.identity).poly)

theorem invSqrtNumeratorWord_spec (t : Tally) (s : Word) :
    (invSqrtNumeratorWord (t, s)).length = t.length + 1 ∧
    value (invSqrtNumeratorWord (t, s)) = invSqrtNumerator (value s) t.length := by
  have hw : tally (t.length + 1) = () :: t := by simpa using recover_tally (() :: t)
  unfold invSqrtNumeratorWord
  simp only
  rw [← hw]
  change (sized (t.length + 1) _).length = _ ∧ value (sized (t.length + 1) _) = _
  refine ⟨sized_length .., ?_⟩
  rw [sized_low, (Carry.division_rules ..).1, (sqrtNumeratorWord_spec t s).2]
  apply Nat.mod_eq_of_lt
  exact (invSqrtNumerator_le (value s) t.length).trans_lt (by
    rw [pow_succ]; have := Nat.two_pow_pos t.length; omega)

/-- Signed complex record for the real reciprocal normalization factor. -/
noncomputable def invSqrtRecord (p w a : ℕ) : Dusk.Grain w := encodeNumerator w (invSqrtNumerator a p)

/-- P192 setup program packing the computed dyadic into its signed complex record. -/
noncomputable def invSqrtRecordWord (x : Tally × Tally × Word) : Dusk.Pair :=
  encodeNumeratorWord (x.2.1, invSqrtNumeratorWord (x.1, x.2.2))

theorem invSqrtRecordWord_poly : Poly invSqrtRecordWord :=
  ((show Poly (fun x : Tally × Tally × Word => x.2.1) from by fun_prop).pair
    ((show Poly (fun x : Tally × Tally × Word => (x.1,x.2.2)) from by fun_prop).compose
      invSqrtNumeratorWord_poly)).compose encodeNumeratorWord_easy.poly

theorem invSqrtRecordWord_spec (p w : Tally) (s : Word) (hw : p.length + 1 ≤ w.length) :
    invSqrtRecordWord (p,w,s) = Dusk.mark (invSqrtRecord p.length w.length (value s)) := by
  have fit : value (invSqrtNumeratorWord (p,s)) < 2^w.length := by
    rw [(invSqrtNumeratorWord_spec p s).2]
    exact invSqrtNumerator_fits _ hw
  rw [invSqrtRecordWord, encodeNumeratorWord_spec _ _ fit, (invSqrtNumeratorWord_spec p s).2]
  simp [invSqrtRecord, encodeNumerator, Grid.wrapMap]

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionOuterChirp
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

/-- Taking the adjoint of a diagonal conjugates each coefficient. -/
noncomputable def OuterChirp.oriented (kind : OuterChirp) (adjoint : Bool) {a : ℕ} (j : Fin a) :
    ℂ := if adjoint then (starRingEnd ℂ) (kind.entry j) else kind.entry j

end ChirpTable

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
open IntegerMultiplication Code Benes.FieldDirectory

noncomputable section

variable {d b k n : ℕ} (w : Fin d → ℕ) (total : ∑ g, w g = k)
    (sel : Fin b → Fin (targetOrder d n).length) (j : ℕ)

noncomputable def controls (i : Fin (controlSlots w sel j).length) : Fin k :=
  finitePort w total ((controlSlots w sel j).get i)

noncomputable def targets (wide : ∀ q, j < w (Chosen sel q)) (q : Fin b) : Fin k :=
  finitePort w total ⟨Chosen sel q,⟨j,wide q⟩⟩

theorem targets_injective (hinj : Function.Injective sel) (wide : ∀ q, j < w (Chosen sel q)) :
    Function.Injective (targets w total sel j wide) :=
  targetBank_injective _ _ _ _ ((targetAxis_injective d n).comp ((targetRank d n).injective.comp hinj)) wide

theorem controls_injective (hinj : Function.Injective sel) : Function.Injective (controls w total sel j) := by
  apply (finitePort w total).injective.comp
  apply List.Nodup.injective_get
  apply List.nodup_append.mpr
  refine ⟨externalSlots_nodup _ _, ?_, ?_⟩
  · apply List.Nodup.sigma
    · exact List.nodup_ofFn.mpr ((targetAxis_injective d n).comp ((targetRank d n).injective.comp hinj))
    · intro g
      exact (List.eraseIdx_sublist _ _).nodup (List.nodup_finRange _)
  · intro x hx y hy he
    subst y
    obtain ⟨⟨q,hq⟩,_⟩ := (localSlots_mem sel j x).mp hy
    exact (externalSlots_mem x).mp hx ⟨_,hq⟩

theorem targets_ne_controls (wide : ∀ q, j < w (Chosen sel q)) (q : Fin b)
    (i : Fin (controlSlots w sel j).length) : targets w total sel j wide q ≠ controls w total sel j i := by
  intro h
  have eq := (finitePort w total).injective h
  have hm := (controlSlots w sel j).get_mem i
  rw [← eq] at hm
  rcases List.mem_append.mp hm with he | hl
  · exact (externalSlots_mem _).mp he ⟨_,rfl⟩
  · exact ((localSlots_mem _ _ _).mp hl).2 rfl

theorem controls_covers {p : Port w} (hp : p ∈ controlSlots w sel j) :
    ∃ i, controls w total sel j i = finitePort w total p := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  exact ⟨i,congrArg (finitePort _ _) hi⟩

end
end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the emitted CRT staging directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code Benes.FieldDirectory Controlled Controlled.PermutationLayout

variable {box : List (ℕ × ℕ)} {k L b n : ℕ} (hb : BoxShape.Valid k L box)

include hb in
theorem total : ∑ g, axisWidth box g = k :=
  (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum

noncomputable abbrev finite (g : Fin box.length) (i : Fin (axisWidth box g)) : Fin k :=
  finitePort _ (total hb) ⟨g,i⟩

theorem complement (g : Fin box.length) (i : Fin (axisWidth box g)) :
    k - 1 - fieldPosition (axisWidth box) (List.finRange box.length) g i = (finite hb g i).val := by
  rw [finite,finitePort_val]
  exact fieldPosition_lsb hb g i

include hb in
theorem position_lt (g : Fin box.length) (i : Fin (axisWidth box g)) :
    fieldPosition (axisWidth box) (List.finRange box.length) g i < k := by
  have h := fieldPosition_lt (axisWidth box) (List.finRange box.length) g (by simp) i
  rwa [← List.ofFn_eq_map,List.sum_ofFn,total hb] at h

end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

noncomputable abbrev boxVolume (box : List (ℕ × ℕ)) := ∏ j, BoxFin.modulus box j

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskedCarry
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

noncomputable abbrev ValidDirectory (k : ℕ) :=
  BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k)

noncomputable abbrev directoryVolume (k : ℕ) := boxVolume (CoprimeBox.box k)

open DigitPacking

end
end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArrays
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered stream semantics of a fixed-exponent multiplication command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint ResidueFourier

noncomputable section
set_option maxHeartbeats 1400000

noncomputable abbrev box (n : ℕ) := CoprimeBox.box (addressBits n)
noncomputable abbrev Axis (n : ℕ) := PaddedBox (BoxFin.modulus (box n)) (BoxFin.padding (box n))
noncomputable abbrev Directory (n : ℕ) := ValidDirectory (addressBits n)

variable {n : ℕ} (h : Directory n)

noncomputable def index : Axis n ≃ Fin (capacity n) :=
  letI := BoxFin.modulus_neZero h
  BoxFin.recordIndex h

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectSum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite sums and dyadic scalar multiples of restricted plans -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset
open scoped BigOperators

variable {A i o : ℕ} {I O K : Type} [Fintype I] [Fintype O] [Fintype K]

noncomputable def emptyPlan : Plan A i o := .mix fun _ _ => (0,0)

@[simp] theorem calls_emptyPlan : (emptyPlan (A := A) (i := i) (o := o)).calls = 0 := rfl

noncomputable def addPlan (p q : Plan A i o) : Plan A i o :=
  (Plan.mix (fun b => Fin.append (fun a => if b = a then (1,0) else (0,0))
    (fun a => if b = a then (1,0) else (0,0)))).seq (p.fork q)

@[simp] theorem calls_addPlan (p q : Plan A i o) : (addPlan p q).calls = p.calls + q.calls := by
  simp [addPlan, Plan.calls]

noncomputable def times (c : Coefficient) (p : Plan A 1 1) : Plan A 1 1 := (Plan.mix fun _ _ => c).seq p

@[simp] theorem calls_times (c : Coefficient) (p : Plan A 1 1) : (times c p).calls = p.calls := by
  simp [times, Plan.calls]

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilDyadicMix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times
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

/-- Convert canonical signed dyadics to the coefficient format of the pass language. -/
noncomputable def encode : Dyadic → Coefficient
  | .zero => (0,0)
  | .ofOdd n (.ofNat k) _ => (n,k)
  | .ofOdd n (.negSucc k) _ => (n * 2^(k+1),0)

variable {a A i o : ℕ} {I O : Type*}

/-- Signed dyadic table in the physical row numbering. For a sequence of
bank operations the enumerations may place sum-type blocks consecutively. -/
noncomputable def rowTable (eo : O × Coord a ≃ Fin o) (ei : I × Coord a ≃ Fin i) (M : Matrix O I (Number a)) :
    Fin o → Fin i → Coefficient :=
  fun u v => encode (flatten M (eo.symm u) (ei.symm v))

/-- One physical mix instruction for a rectangular matrix of extension scalars. -/
noncomputable def rowMix (A : ℕ) (eo : O ≃ Fin o) (ei : I ≃ Fin i) (M : Matrix O I (Number a)) :
    Plan A (i * 2^a) (o * 2^a) :=
  .mix (rowTable (rowEquiv a eo) (rowEquiv a ei) M)

@[simp] theorem rowMix_calls (eo : O ≃ Fin o) (ei : I ≃ Fin i) (M : Matrix O I (Number a)) :
    (rowMix A eo ei M).calls = 0 := rfl

end PencilDyadicMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectBinary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev Label (L b : ℕ) := BitLabel L b

end KernelPass.Rect.Binary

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

/-- The sizes are part of the finite description, so they may grow as the
requested rational exponent decreases. -/
structure Candidate where
  arity : ℕ
  rows : ℕ
  program : Plan arity rows rows

namespace Candidate

/-- The semantic and quantitative conditions required by the binary recursion. -/
noncomputable def Good (num den : ℕ) (t : Candidate) : Prop :=
  5 ≤ t.arity ∧ 2 ≤ t.rows ∧ Correct t.program ∧
    (t.program.calls : ℝ) / t.rows < (t.arity : ℝ) ^ ((num : ℝ) / den)

end Candidate
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassLabelBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls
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

/-- Group-local operations with no child transforms may be synthesized a row
at a time. The output enumeration is independent of the input enumeration. -/
noncomputable def localGroups (ei : L × Fin i ≃ Fin K) (eo : L × Fin o ≃ Fin U)
    (p : L → Plan A i o) : Plan A K U :=
  collect U fun b =>
    let v := (eo.symm b).1
    let j := (eo.symm b).2
    (route (fun _ : Fin 1 => j)).seq ((p v).seq (route (fun k => ei (v,k))))

theorem calls_localGroups (ei : L × Fin i ≃ Fin K) (eo : L × Fin o ≃ Fin U)
    (p : L → Plan A i o) (hp : ∀ v, (p v).calls = 0) :
    (localGroups ei eo p).calls = 0 := by
  simp [localGroups, calls, hp]

/-- Share the two bank conversions across local tables with label-specific
per-column signature queries. -/
noncomputable def groupTable {m : ℕ} (e : L × Fin i ≃ Fin K) (test : L → Column A → Fin m → ZMod 2)
    (T : (Fin m → ZMod 2) → Fin i → Fin i → Coefficient) : Plan A K K :=
  (convertBank A K).seq ((localGroups e e (fun v => matrixTable (test v) T)).seq (convertBank A K))

theorem calls_groupTable {m : ℕ} (e : L × Fin i ≃ Fin K)
    (test : L → Column A → Fin m → ZMod 2) (T : (Fin m → ZMod 2) → Fin i → Fin i → Coefficient) :
    (groupTable e test T).calls = K*A+K*A := by
  simp only [groupTable, calls, calls_convertBank, calls_localGroups _ _ _ (fun _ => calls_matrixTable ..),
    zero_add]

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

noncomputable abbrev CheckRows (a s : ℕ) := Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) (Number a)

end PencilDyadicMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassLabelRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full-rate binary repair on a jointly routed pencil

A single call to the pencil stage operates on every label. At the repair
boundary each label has its own independent pair of syndrome banks, while
the sharing inside the four predictors is preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix PencilSearch PencilDescent PencilDyadicMix CyclotomicCode

variable {A h m N : ℕ} {L : Type*}

/-- Constant extension-valued row mixing, separately on the linear data lanes
of each label. -/
noncomputable def labelMix {i o a : ℕ} (e : L ≃ Fin N) (M : Matrix (Fin o) (Fin i) (Number a)) :
    Plan A (N*(i*2^a)) (N*(o*2^a)) :=
  localGroups (groupIndex e _) (groupIndex e _) (fun _ => rowMix A (.refl _) (.refl _) M)

@[simp] theorem calls_labelMix {i o a : ℕ} (e : L ≃ Fin N)
    (M : Matrix (Fin o) (Fin i) (Number a)) : (labelMix (A := A) e M).calls = 0 :=
  calls_localGroups _ _ _ (fun _ => rfl)

noncomputable def labelTable {s a : ℕ} (e : L ≃ Fin N) (test : L → Column A → Signature m)
    (T : Signature m → CheckRows a s) : Plan A (N*(s*2^a)+N*(s*2^a)) (N*(s*2^a)+N*(s*2^a)) :=
  groupTable (doubleIndex (groupIndex e _)) test (fun k => rowTable (checkEquiv a s) (checkEquiv a s) (T k))

@[simp] theorem calls_labelTable {s a : ℕ} (e : L ≃ Fin N) (test : L → Column A → Signature m)
    (T : Signature m → CheckRows a s) : (labelTable e test T).calls = 4*N*(s*2^a)*A := by
  rw [labelTable, calls_groupTable]
  ring

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassOuterCorrection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restoring the normalized Walsh transform after the binary query product -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset PencilSearch PencilDescent BinaryQuery

variable {A h n m u N : ℕ} {L : Type*}

noncomputable def wrap (front back : Plan A 1 1) (p : Plan A n n) : Plan A n n :=
  ((perRow (fun _ => back)).seq p).seq (perRow fun _ => front)

@[simp] theorem calls_wrap (front back : Plan A 1 1) (p : Plan A n n)
    (hf : front.calls = 0) (hb : back.calls = 0) : (wrap front back p).calls = p.calls := by
  simp [wrap, calls, hf, hb]

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableAddressLeaves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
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


theorem value_pairCode {A : ℕ} (y x : Column A) (a : Fin A) :
    KernelComputableDyadic.value (pairCode (packColumn A y) (packColumn A x) a) = pairEntry (y a) (x a) := by
  have h : signBit (packColumn A y) (packColumn A x) a =
      (y a 0 * x a 0 + y a 1 * x a 1).val := by
    have bit₀ (t : Column A) : bitAt (packColumn A t) a 0 = (t a 0).val := bitAt_packColumn t a 0
    have bit₁ (t : Column A) : bitAt (packColumn A t) a 1 = (t a 1).val := bitAt_packColumn t a 1
    simp only [signBit, bit₀, bit₁]
    rfl
  simp only [pairCode, h, pairEntry]
  by_cases e : y a 0 * x a 0 + y a 1 * x a 1 = 0
  · simp [e]
  · have ne : (y a 0 * x a 0 + y a 1 * x a 1).val ≠ 0 := fun h => e (Fin.ext h)
    simp [e, ne]

theorem value_localChild {A : ℕ} (a : Fin A) (y x : Column A) :
    KernelComputableDyadic.value (localChild A a (packColumn A y) (packColumn A x)) = childEntry a y x := by
  have same : (∀ z < A, z = a.val ∨ pairAt (packColumn A y) z = pairAt (packColumn A x) z) ↔
      ∀ z : Fin A, z ≠ a → x z = y z := by
    constructor
    · intro hp z hne
      simpa only [pairAt_packColumn, Fin.val_inj, Equiv.apply_eq_iff_eq] using
        ((hp z.val z.isLt).resolve_left (fun e => hne (Fin.ext e))).symm
    · intro hp z hz
      let k := (⟨z,hz⟩ : Fin A)
      by_cases e : k = a
      · exact Or.inl (congrArg Fin.val e)
      · right
        change pairAt (packColumn A y) k.val = pairAt (packColumn A x) k.val
        rw [pairAt_packColumn, pairAt_packColumn, hp k e]
  simp only [localChild, childEntry, same, apply_ite KernelComputableDyadic.value, value_pairCode, KernelComputableDyadic.value_zero]

theorem value_child {A h : ℕ} (a : Fin A) (y x : Addr A h) :
    KernelComputableDyadic.value (child A h a (pack A h y) (pack A h x)) = ((Plan.child a).eval h) (0,y) (0,x) := by
  simp only [child, value_rangeProduct, letter_pack, value_localChild, Plan.eval]

theorem value_target {A h W : ℕ} (b i : Fin W) (y x : Addr A h) :
    KernelComputableDyadic.value (target A h b i (pack A h y) (pack A h x)) = KernelPass.target A W h (b,y) (i,x) := by
  simp [target, KernelPass.target, Fin.val_inj, apply_ite KernelComputableDyadic.value, value_rangeProduct, letter_pack, value_pairCode]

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

theorem matrixMatches_iff {A W h : ℕ} {p : Plan A W W} {t : Table}
    (ht : Represents (W*volume A h) (bankIndex (pack A h)) (bankIndex (pack A h)) t (p.eval h)) :
    matrixMatches A W h t ↔ p.eval h = KernelPass.target A W h := by
  let V := volume A h
  let num (v : Fin W × Addr A h) := bankIndex (pack A h) v
  have lt (v : Fin W × Addr A h) : num v < W*V := by
    change v.1.val * V + (pack A h v.2).val < W*V
    have hv := (pack A h v.2).isLt
    change _ < V at hv
    calc
      _ < v.1.val * V + V := Nat.add_lt_add_left hv _
      _ = (v.1.val+1)*V := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ v.1.isLt
  have entry_iff (u v : Fin W × Addr A h) : entryMatches A W h t (num u) (num v) ↔
      p.eval h u v = KernelPass.target A W h u v := by
    unfold entryMatches
    dsimp only
    rw [KernelComputableDyadic.equal_iff, ht u v]
    have e (i : Fin W × Addr A h) : num i / volume A h = i.1.val ∧
        num i % volume A h = (pack A h i.2).val := by
      have hlt : (pack A h i.2).val < volume A h := (pack A h i.2).isLt
      change (i.1.val * volume A h + _) / _ = _ ∧ (i.1.val * volume A h + _) % _ = _
      rw [Nat.mul_comm i.1.val (volume A h), Nat.mul_add_div (volume_pos _ _), Nat.mul_add_mod,
        Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_zero]
      exact ⟨rfl,rfl⟩
    rw [(e u).1,(e v).1,(e u).2,(e v).2,value_target]
  constructor
  · intro obs
    ext u v
    exact (entry_iff u v).mp (obs (num u) (lt u) (num v) (lt v))
  · intro he r hr c hc
    let read (n : ℕ) (hn : n < W*V) : Fin W × Addr A h :=
      (⟨n/V, (Nat.div_lt_iff_lt_mul (volume_pos A h)).mpr hn⟩,
        (pack A h).symm ⟨n%V,Nat.mod_lt _ (volume_pos A h)⟩)
    have inv (n : ℕ) (hn : n < W*V) : num (read n hn) = n := by
      change n/V * V + (pack A h ((pack A h).symm _)).val = _
      rw [Equiv.apply_symm_apply]
      exact Nat.div_add_mod' _ _
    have e := (entry_iff (read r hr) (read c hc)).mpr (congrFun (congrFun he _) _)
    simpa only [inv] using e

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableEncode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completeness of the numerical template enumeration -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax.Packed

open KernelComputableDyadic KernelComputableSelector

variable {A i o : ℕ}

noncomputable def mixValues (f : Fin o → Fin i → Coefficient) : List Code :=
  List.ofFn fun j : Fin (o*i) => ofCoefficient
    (f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

theorem mixValues_get (f : Fin o → Fin i → Coefficient) (b : Fin o) (a : Fin i) :
    coefficient ((mixValues f).getD (b.val*i+a.val) zero) = f b a := by
  have hidx : b.val*i+a.val = (finProdFinEquiv (b,a)).val := by
    change _ = a.val + i*b.val
    ac_rfl
  have hb : (finProdFinEquiv (b,a)).val < (mixValues f).length := by
    rw [mixValues, List.length_ofFn]
    exact (finProdFinEquiv (b,a)).isLt
  rw [hidx, List.getD_eq_getElem _ _ hb]
  simp only [mixValues, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, coefficient_ofCoefficient]

/-- The code is a finite prefix list, with all tables serialized literally. -/
noncomputable def encode {A i o : ℕ} : Plan A i o → List Op
  | @Plan.mix _ i o t => [(0,[i,o],mixValues t)]
  | .xor (a,b) => [(1,[a.val,b.val],[])]
  | .scale q f t => [(2,q :: encodeTests f,encodeTable t)]
  | .child a => [(3,[a.val],[])]
  | .seq p q => (4,[],[]) :: encode p ++ encode q
  | .parallel p q => (5,[],[]) :: encode p ++ encode q

theorem fold_encode {A i o : ℕ} (p : Plan A i o) (s : List (Packed A)) :
    (encode p).foldr (algebra A).step s = (mk i o p) :: s := by
  induction p generalizing s with
  | @mix i o f =>
    change mk i o (.mix fun b a => coefficient ((mixValues f).getD (b.val*i+a.val) zero)) :: s = _
    rw [funext fun b => funext (mixValues_get f b)]
  | xor g =>
    obtain ⟨a,b⟩ := g
    simp [encode, Algebra.step, algebra, leaf, arg, a.isLt, b.isLt]
  | scale q f t =>
    change mk 1 1 (.scale q (test A q (encodeTests f)) (table (encodeTable t))) :: s = _
    rw [test_encode, table_encode]
  | child a =>
    simp [encode, Algebra.step, algebra, leaf, arg, a.isLt]
  | seq p q ihp ihq =>
    simp only [encode, List.foldr_append, List.foldr_cons]
    rw [ihq, ihp]
    change seq (mk _ _ p) (mk _ _ q) :: s = _
    simp [seq]
  | parallel p q ihp ihq =>
    simp only [encode, List.foldr_append, List.foldr_cons]
    rw [ihq, ihp]
    rfl

theorem decode_encode (p : Plan A i o) : decode A (encode p) = mk i o p := by
  simp [decode, Algebra.parse, fold_encode]

end KernelPass.ComputableSyntax.Packed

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

noncomputable def packedCandidate {A : ℕ} : Packed A → Candidate
  | ⟨i,o,p⟩ => if e : o = i then ⟨A,i,e ▸ p⟩ else ⟨0,0,.mix Fin.elim0⟩

@[simp] theorem packedCandidate_square {A W : ℕ} (p : Plan A W W) :
    packedCandidate ⟨W,W,p⟩ = ⟨A,W,p⟩ := dite_eq_left rfl

noncomputable def interpreted (r : Raw) := packedCandidate (Packed.decode r.1 r.2)

noncomputable def readRaw (n : ℕ) : Raw := (Encodable.decode n).getD (0,[])

@[simp] theorem readRaw_encode (r : Raw) : readRaw (Encodable.encode r) = r := by rw [readRaw, Encodable.encodek]; rfl

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableMatrixBlock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient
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

variable {α : Type*} [Primcodable α]

/-- The row-major direct sum implements the parallel node for each in-range address.
The address code may be any numbering shared by its two children. -/
theorem block_represents {o u i j n : ℕ} {X : Type} (address : X → Fin n)
    (xs ys : Table) (M : Matrix (Fin o × X) (Fin i × X) ℚ)
    (N : Matrix (Fin u × X) (Fin j × X) ℚ)
    (hm : Represents (i*n) (bankIndex address) (bankIndex address) xs M)
    (hn : Represents (j*n) (bankIndex address) (bankIndex address) ys N) :
    Represents ((i+j)*n) (bankIndex address) (bankIndex address) (block (o*n) (u*n) (i*n) (j*n) xs ys) (KernelPass.directSum M N) := by
  rintro ⟨r,y⟩ ⟨c,x⟩
  simp only [bankIndex]
  have hrow := slot_lt r (address y)
  have hcol := slot_lt c (address x)
  rw [Nat.add_mul] at hrow hcol ⊢
  rw [block, entry_make _ hrow hcol]
  clear hrow hcol
  cases r using Fin.addCases <;> cases c using Fin.addCases <;> rename_i a b
  · simpa [KernelPass.directSum, bankIndex, slot_lt a (address y), slot_lt b (address x)] using hm (a,y) (b,x)
  · simp [KernelPass.directSum, slot_lt a (address y), Nat.add_mul, Nat.add_assoc]
  · simp [KernelPass.directSum, slot_lt b (address x), Nat.add_mul, Nat.add_assoc]
  · simpa [KernelPass.directSum, bankIndex, Nat.add_mul, Nat.add_assoc] using hn (a,y) (b,x)

end KernelComputableMatrix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableAddressXor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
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

theorem changeColumn_pack {A : ℕ} (a b : Fin A) (x : Column A) :
    changeColumn A a b (packColumn A x) = (packColumn A (xorColumn (a,b) x)).val := by
  apply assemble_eq (fun r => packSig 2 (xorColumn (a,b) x r))
  intro r
  apply assemble_eq (xorColumn (a,b) x r)
  intro j
  simp only [changeBit, bitAt_packColumn, ne_eq, Fin.val_inj, xorColumn]
  by_cases h : a ≠ b ∧ r = a <;> simp only [h, ite_false, if_false] <;> rfl

theorem xorAddress_pack {A h : ℕ} (a b : Fin A) (x : Addr A h) :
    xorAddress A h a b (pack A h x) = (pack A h (xorColumn (a,b) ∘ x)).val := by
  apply assemble_eq (fun c => packColumn A (xorColumn (a,b) (x c)))
  intro c
  rw [letter_pack, changeColumn_pack]

theorem value_xorEntry {A h : ℕ} (a b : Fin A) (y x : Addr A h) :
    KernelComputableDyadic.value (xorEntry A h a b (pack A h y) (pack A h x)) =
      ((Plan.xor (a,b)).eval h) (0,y) (0,x) := by
  simp [xorEntry, xorAddress_pack, Fin.val_inj, apply_ite KernelComputableDyadic.value, Plan.eval]

end KernelComputableAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableLeaves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableMatrix.block_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive dense matrices for the binary template leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax
open KernelComputableAddress KernelComputableMatrix

/-- Each numerical leaf acts on a pair of bank rows and a pair of packed addresses. -/
noncomputable def leafScalar (A h : ℕ) (op : Op) (b i y x : ℕ) : Scalar :=
  if op.1 = 0 then if x = y then entry (arg op 0) op.2.2 b i else KernelComputableDyadic.zero else
  if op.1 = 1 then if arg op 0 < A ∧ arg op 1 < A then
    xorEntry A h (arg op 0) (arg op 1) y x else KernelComputableDyadic.zero else
  if op.1 = 2 then KernelComputableSelector.entry A h (arg op 0) op.2.1.tail op.2.2 y x else
  if op.1 = 3 ∧ arg op 0 < A then child A h (arg op 0) y x else KernelComputableDyadic.zero

/-- Materialize a row-major table with the dimensions of the verified leaf parser. -/
noncomputable def leafTable (A h : ℕ) (op : Op) : Table :=
  let n := (4^A)^h
  let sh := Shape.leaf A op
  make (sh.1.2*n) (sh.1.1*n) fun r s =>
    leafScalar A h op (r/n) (s/n) (r%n) (s%n)

variable {X : Type*} [Primcodable X]

theorem primrec_leafScalar {A h b i y x : X → ℕ} {op : X → Op}
    (hA : Primrec A) (hh : Primrec h) (hop : Primrec op) (hb : Primrec b)
    (hi : Primrec i) (hy : Primrec y) (hx : Primrec x) :
    Primrec (fun t => leafScalar (A t) (h t) (op t) (b t) (i t) (y t) (x t)) := by
  have tag := Primrec.fst.comp hop
  have param (j : ℕ) := primrec_arg.comp hop (Primrec.const j)
  have vs := (Primrec.snd.comp Primrec.snd).comp hop
  have tests := Primrec.list_tail.comp ((Primrec.fst.comp Primrec.snd).comp hop)
  have hm := Primrec.ite (Primrec.eq.comp hx hy)
    (KernelComputableMatrix.primrec_entry (param 0) vs hb hi) (Primrec.const KernelComputableDyadic.zero)
  have hg := Primrec.ite ((Primrec.nat_lt.comp (param 0) hA).and (Primrec.nat_lt.comp (param 1) hA))
    (primrec_xorEntry hA hh (param 0) (param 1) hy hx) (Primrec.const KernelComputableDyadic.zero)
  have hs := KernelComputableSelector.primrec_entry hA hh (param 0) tests vs hy hx
  have hc := Primrec.ite ((Primrec.eq.comp tag (Primrec.const 3)).and (Primrec.nat_lt.comp (param 0) hA))
    (primrec_child hA hh (param 0) hy hx) (Primrec.const KernelComputableDyadic.zero)
  exact Primrec.ite (Primrec.eq.comp tag (Primrec.const 0)) hm
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 1)) hg
      (Primrec.ite (Primrec.eq.comp tag (Primrec.const 2)) hs hc))

theorem primrec_leafTable {A h : X → ℕ} {op : X → Op}
    (hA : Primrec A) (hh : Primrec h) (hop : Primrec op) :
    Primrec (fun t => leafTable (A t) (h t) (op t)) := by
  have hn := primrec_pow (primrec_pow (Primrec.const 4) hA) hh
  have sh := Shape.primrec_leaf.comp hA hop
  have hi := (Primrec.fst.comp Primrec.fst).comp sh
  have ho := (Primrec.snd.comp Primrec.fst).comp sh
  let Y := X × ℕ × ℕ
  have r : Primrec (fun t : Y => t.2.1) := Primrec.fst.comp Primrec.snd
  have s : Primrec (fun t : Y => t.2.2) := Primrec.snd.comp Primrec.snd
  have n := hn.comp (Primrec.fst (β := ℕ × ℕ))
  exact primrec_make (f := fun u r s =>
      let n := (4^A u)^h u
      leafScalar (A u) (h u) (op u) (r/n) (s/n) (r%n) (s%n))
    (Primrec.nat_mul.comp ho hn) (Primrec.nat_mul.comp hi hn)
    (primrec_leafScalar (hA.comp Primrec.fst) (hh.comp Primrec.fst) (hop.comp Primrec.fst)
      (Primrec.nat_div.comp r n) (Primrec.nat_div.comp s n) (Primrec.nat_mod.comp r n) (Primrec.nat_mod.comp s n))

theorem entry_leafTable {A h : ℕ} (op : Op) {R I : ℕ} (hout : (Shape.leaf A op).1.2 = R)
    (hin : (Shape.leaf A op).1.1 = I) (b : Fin R) (i : Fin I) (y x : Addr A h) :
    entry (I*((4^A)^h)) (leafTable A h op) (bankIndex (pack A h) (b,y)) (bankIndex (pack A h) (i,x)) =
      leafScalar A h op b i (pack A h y) (pack A h x) := by
  let n := (4^A)^h
  have pos : 0 < n := by dsimp [n] <;> positivity
  have ltidx {K : ℕ} (k : Fin K) (z : Fin n) : k.val*n + z.val < K*n :=
    (Nat.add_lt_add_left z.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n k.isLt)
  have dividx {K : ℕ} (k : Fin K) (z : Fin n) : (k.val*n+z.val)/n = k.val := by
    rw [Nat.mul_comm k.val n, Nat.mul_add_div pos, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
  have modidx {K : ℕ} (k : Fin K) (z : Fin n) : (k.val*n+z.val)%n = z.val := by simp [Nat.mod_eq_of_lt z.isLt]
  simp only [leafTable, hout, hin, bankIndex]
  rw [entry_make _ (ltidx b (pack A h y)) (ltidx i (pack A h x)),
    dividx, dividx, modidx, modidx]

noncomputable def LeafCorrect {A h : ℕ} (op : Op) (y x : Addr A h) (p : Packed A) : Prop :=
  ∀ (b : Fin p.o) (i : Fin p.i), KernelComputableDyadic.value
    (leafScalar A h op b i (pack A h y) (pack A h x)) = p.plan.eval h (b,y) (i,x)

theorem value_leafScalar (A h : ℕ) (op : Op) (y x : Addr A h) :
    LeafCorrect op y x (Packed.leaf A op) := by
  unfold Packed.leaf
  split_ifs with mix gor a b scale child ca <;> unfold LeafCorrect
  · intro u v
    simp [leafScalar, mix, Plan.eval, Fin.val_inj, apply_ite KernelComputableDyadic.value, entry]
  · intro u v
    simpa [leafScalar, gor, a, b, Plan.eval] using
      value_xorEntry (⟨_,a⟩ : Fin A) (⟨_,b⟩ : Fin A) y x
  · intro u v
    simp [leafScalar, gor, b, Packed.zeroRow, Plan.eval, value]
  · intro u v
    simp [leafScalar, gor, a, Packed.zeroRow, Plan.eval, value]
  · intro u v
    simpa [leafScalar, scale, Plan.eval] using
      KernelComputableSelector.entry_eval (q := arg op 0) op.2.1.tail op.2.2 y x
  · intro u v
    simpa [leafScalar, child, ca, Plan.eval] using
      value_child (⟨_,ca⟩ : Fin A) y x
  · intro u v
    simp [leafScalar, mix, gor, scale, ca, Packed.zeroRow, Plan.eval, value]
  · intro u
    exact Fin.elim0 u

theorem leafTable_represents (A h : ℕ) (op : Op) :
    (Packed.leaf A op).Represents h (leafTable A h op) := by
  rintro ⟨b,y⟩ ⟨i,x⟩
  have hshape := (Packed.leaf_shape A op).symm
  exact (congrArg KernelComputableDyadic.value (entry_leafTable op
    (congrArg (fun s : Shape => s.1.2) hshape) (congrArg (fun s : Shape => s.1.1) hshape) b i y x)).trans
    (value_leafScalar A h op y x b i)

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassComputableComposite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableEntryMatches
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_route _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls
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

noncomputable def denseAlgebra (A h : ℕ) : Algebra State where
  empty := (Shape.empty, [])
  leaf op := (Shape.leaf A op, leafTable A h op)
  seq := stackSeq ((4^A)^h)
  parallel := stackParallel ((4^A)^h)

/-- Dense dyadic matrix of the decoded plan at a given width. -/
noncomputable def compiledTable (A h : ℕ) (ops : List Op) : Table := ((denseAlgebra A h).parse ops).2

theorem primrec_compiledTable {X : Type*} [Primcodable X] {A h : X → ℕ} {ops : X → List Op}
    (hA : Primrec A) (hh : Primrec h) (hops : Primrec ops) :
    Primrec fun x => compiledTable (A x) (h x) (ops x) := by
  have hn : Primrec fun x => (4 ^ A x) ^ h x :=
    Generator.primrecNatPow.comp (Generator.primrecNatPow.comp (.const 4) hA) hh
  apply Primrec.snd.comp
  apply primrec_parse (fun x => denseAlgebra (A x) (h x)) (Shape.empty,[]) (fun _ => rfl)
  · exact ((Shape.primrec_leaf.comp (hA.comp .fst) .snd).pair
      (primrec_leafTable (hA.comp .fst) (hh.comp .fst) .snd)).to₂
  · exact (primrec_stackSeq (hn.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  · exact (primrec_stackParallel (hn.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  · exact hops

noncomputable def Rel {A : ℕ} (h : ℕ) (p : Packed A) (s : State) : Prop :=
  p.shape = s.1 ∧ Packed.Represents h p s.2

theorem empty_rel (A h : ℕ) : Rel h (Packed.empty A) (Shape.empty,[]) := by
  refine ⟨rfl, ?_⟩
  intro r
  exact Fin.elim0 r.1

theorem seq_rel {A h : ℕ} (p q : Packed A) (l r : State)
    (hl : Rel h p l) (hr : Rel h q r) :
    Rel h (Packed.seq p q) (stackSeq ((4^A)^h) l r) := by
  rcases l with ⟨lshape,l⟩
  rcases r with ⟨rshape,r⟩
  rcases hl with ⟨rfl,hl⟩
  rcases hr with ⟨rfl,hr⟩
  refine ⟨Packed.seq_shape _ _, ?_⟩
  rcases p with ⟨pi,po,p⟩
  rcases q with ⟨qi,qo,q⟩
  by_cases hmatch : qo = pi
  · subst qo
    have heq : Packed.seq (⟨pi,po,p⟩ : Packed A) ⟨qi,pi,q⟩ = ⟨qi,po,p.seq q⟩ := by
      unfold Packed.seq
      split
      · rfl
      · contradiction
    rw [heq]
    simpa [Packed.shape, Packed.Represents, Plan.eval, stackSeq] using
      represents_bank_product (pack A h) (p.eval h) (q.eval h) l r hl hr
  · simpa [Packed.seq, Packed.shape, stackSeq, hmatch] using
      (empty_rel A h).2

theorem parallel_rel {A h : ℕ} (p q : Packed A) (l r : State)
    (hl : Rel h p l) (hr : Rel h q r) :
    Rel h (Packed.parallel p q) (stackParallel ((4^A)^h) l r) := by
  rcases l with ⟨lshape,l⟩
  rcases r with ⟨rshape,r⟩
  rcases hl with ⟨rfl,hl⟩
  rcases hr with ⟨rfl,hr⟩
  exact ⟨rfl, block_represents (pack A h) l r (p.plan.eval h) (q.plan.eval h) hl hr⟩

/-- Every in-range block and address of the computed table has the entry of
the decoded typed plan, for arbitrary raw bytecode and width. -/
theorem compiledTable_represents (A h : ℕ) (ops : List Op) :
    Packed.Represents h (Packed.decode A ops) (compiledTable A h ops) := by
  have hrel : Rel h ((Packed.algebra A).parse ops) ((denseAlgebra A h).parse ops) :=
    Algebra.parse_rel (Rel h) (empty_rel A h)
      (fun op => ⟨Packed.leaf_shape A op, leafTable_represents A h op⟩) seq_rel parallel_rel ops
  exact hrel.2

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSelectorDecode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a flat binary address into the columns of a Fourier template

For `n + 1` slots of width `f`, the address consists of `n + 1` consecutive
runs of `f` bits in slot order. Both round trips preserve every bit, including
leading zeroes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelSelectorAlign

/-- Decode successive `f`-bit slots into columns of an address. -/
noncomputable def decode : (n f : ℕ) → List Bool → List (Column n)
  | 0, f, bits => bits.take f
  | n+1, f, bits => (bits.take f).zip (decode n f (bits.drop f))

@[simp] theorem decode_flatBits : ∀ (n : ℕ) (xs : List (Column n)),
    decode n xs.length (flatBits n xs) = xs
  | 0, xs => by simp [decode, flatBits, bitStreams]
  | n+1, xs => by
    change (((xs.map Prod.fst) ++ flatBits n (xs.map Prod.snd)).take xs.length).zip
      (decode n xs.length (((xs.map Prod.fst) ++ flatBits n (xs.map Prod.snd)).drop xs.length)) = xs
    have len : (xs.map Prod.fst).length = xs.length := List.length_map _
    rw [← len, List.take_left, List.drop_left, len, ← List.length_map (as := xs) Prod.snd,
      decode_flatBits, List.zip_map']
    simp

end KernelSelectorAlign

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

/-- All addresses in physical slot order, decoded into rectangular columns. -/
noncomputable def addressColumns (a f : ℕ) : List (List (Column a)) :=
  (shoots 2 (tally ((a+1)*f))).map fun w => decode a f (w.map digitBit)

end KernelSelector

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleStream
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
open KernelSelectorAlign (Column slots flatBits get ofFn)

/-- Join two successive columns of individual bits to recover the template's
paired column. Slots are the most significant fields. -/
noncomputable def paired {a : ℕ} (u v : Column a) : KernelPass.Column (a+1) :=
  fun i j => if j = 0 then (get a u i).toNat else (get a v i).toNat

noncomputable def split (a : ℕ) (c : KernelPass.Column (a+1)) (j : Fin 2) : Column a :=
  ofFn a fun i => decide (c i j = 1)

@[simp] theorem split_paired_left {a : ℕ} (u v : Column a) :
    split a (paired u v) 0 = u := by
  have e : (fun i : Fin (a+1) => decide (paired u v i 0 = 1)) = get a u := by
    funext i
    cases h : get a u i <;> simp [paired, h]
  simp [split, e]

@[simp] theorem split_paired_right {a : ℕ} (u v : Column a) :
    split a (paired u v) 1 = v := by
  have e : (fun i : Fin (a+1) => decide (paired u v i 1 = 1)) = get a v := by
    funext i
    cases h : get a v i <;> simp [paired, h]
  simp [split, e]

/-- Stream of single-bit columns in physical left-to-right order. Each pair
comes from one column of the normalized plan. -/
noncomputable def singleColumns {a : ℕ} (s : List (KernelPass.Column (a+1))) : List (Column a) :=
  s.flatMap fun c => [split a c 0, split a c 1]

noncomputable def tick {a q : ℕ} (test : KernelPass.Column (a+1) → Fin q → ZMod 2)
    (r : Option (Column a) × (Fin q → ZMod 2)) (x : Column a) :
    Option (Column a) × (Fin q → ZMod 2) :=
  match r.1 with
  | none => (some x,r.2)
  | some u => (none,r.2 + test (paired u x))

/-- Binary code for the finite state selected by the column scans. -/
noncomputable def tag {a q : ℕ} (test : KernelPass.Column (a+1) → Fin q → ZMod 2) (l : List (Column a)) :
    Fin (2^q) := finFunctionFinEquiv (l.foldl (tick test) (none,0)).2

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixValue
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-denominator evaluation of a dyadic mixing row

The row constants determine one binary denominator. Multiplication by their signed
integer numerators and exact addition precede a single fixed-point division.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication KernelPass Matrix
open scoped BigOperators

variable {i o A h : ℕ}

/-- Fractional width shared by the whole row, including when the row is empty. -/
noncomputable def denom (r : Fin i → Coefficient) : ℕ := Finset.univ.sup fun j => (r j).2

/-- Numerator in units of the common denominator. -/
noncomputable def numerator (D : ℕ) (a : Coefficient) : ℤ := a.1 * 2 ^ (D - a.2)

/-- Exact Gaussian-integer accumulator before the right shift. -/
noncomputable def accum (r : Fin i → Coefficient) (x : Fin i → Grid.Cell) : Grid.Cell :=
  ∑ j, numerator (denom r) (r j) • x j

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMix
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

noncomputable def natScale (n : ℕ) (s : Grid.S) : Grid.S := (s.1, Bits.scale n s.2)

/-- Signed scaling by a template numerator, with the magnitude multiplication compiled
using the P192 fixed-integer word program. -/
noncomputable def signedScale : ℤ → Grid.S → Grid.S
  | .ofNat n => natScale n
  | .negSucc n => fun s => Grid.neg (natScale (n+1) s)

noncomputable def scaleRecord (c : ℤ) (s : Grid.Coef) : Grid.Coef :=
  (signedScale c s.1, signedScale c s.2)

noncomputable def zeroRecord : Grid.Coef := ((false, []), (false, []))

noncomputable def sumRecords {i : ℕ} (v : Fin i → Grid.Coef) : Grid.Coef :=
  (List.ofFn v).foldr (fun a b => Grid.plusG (a,b)) zeroRecord

/-- Accumulate a full row on the sign-and-magnitude representation. -/
noncomputable def accumulateRow {i : ℕ} (r : Fin i → Coefficient) (xs : List Dusk.Pair) : Grid.Coef :=
  sumRecords (fun j => scaleRecord (numerator (denom r) (r j))
    (Grid.disp (Iter.pick ([], []) (xs, tally j.val))))

/-- The output width ruler counts magnitude bits including the sign-code redundancy. -/
noncomputable def mixMarked {i o : ℕ} (c : Fin o → Fin i → Coefficient)
    (a : Tally × List Dusk.Pair) : List Dusk.Pair :=
  List.ofFn fun b => Grid.spell (Grid.fit (a.1,
    Grid.rest (tally (denom (c b)), accumulateRow (c b) a.2)))

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleRecord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One selected dyadic multiplication on a marked complex record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleRecord
open IntegerMultiplication Code KernelPass KernelPassMix

noncomputable def row (c : Coefficient) : Fin 1 → Coefficient := fun _ => c

/-- The signed fixed-point implementation uses the magnitude width of the first
coordinate to re-encode both coordinates. -/
noncomputable def applyCoeff (c : Coefficient) (x : Dusk.Pair) : Dusk.Pair :=
  (mixMarked (fun _ : Fin 1 => row c) (ruler x.1,[x])).headD ([],[])

end KernelScaleRecord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCartesian
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

/-- Copy one right-hand value into every record of a stream, preserving order. -/
theorem broadcastRight :
    Computes (fun s : List X × Y => size s.1 + (s.1.length + 1) * size s.2)
      (fun s => s.1.map fun x => (x, s.2)) := by
  let copies (s : List X × Y) := List.replicate s.1.length s.2
  have prep : Easy (fun s : List X × Y => (s.1, ruler s.1, s.2)) := by fun_prop
  have dup := (generate.on (fun s : List X × Y => (ruler s.1,s.2))).right
    (fun s => send s.1)
  simp only [ruler_length] at dup
  have alg := (Task.compose prep dup).compose <| zip_spec.on
    (fun s : List X × Y => ⟨(s.1, copies s), by simp [copies]⟩)
  simpa only [copies, zipConstantRight] using (alg.bound 6 (b' := fun s =>
    size s.1 + (s.1.length + 1) * size s.2) (fun s => by
      change size s + (size s.1 + (s.1.length+1)*size s.2) +
          size (s.1,copies s) + 1 ≤ _
      simp only [copies, size_prod, sizeReplicate, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul]
      have hlen := Nat.le_mul_of_pos_right s.1.length (size_pos s.2)
      omega))

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- The labels used to state the semantics may include independent spectators.
The machine receives the three unary shape parameters and the bank. -/
structure Layout (a : ℕ) (I F : Type) where
  h : I → ℕ
  prefixCount : I → ℕ
  suffixCount : I → ℕ
  prefix_pos : ∀ i, 0 < prefixCount i
  suffix_pos : ∀ i, 0 < suffixCount i
  rows : I → List F
  coord : (i : I) → F → Addr (a+1) (h i)
  address_order : ∀ i, (rows i).map (fun z => singleColumns (List.ofFn (coord i z))) =
    expand (prefixCount i) (suffixCount i) (KernelSelector.addressColumns a (2*h i))

variable {a q : ℕ} {I F : Type} (L : Layout a I F)

noncomputable def width (i : I) := (a+1)*(2*L.h i)

noncomputable def header (i : I) := ((tally (L.prefixCount i), tally (L.suffixCount i)), tally (width L i))

noncomputable def signature (test : Column (a+1) → Fin q → ZMod 2) (i : I) (z : F) :
    Fin q → ZMod 2 := ∑ j, test (L.coord i z j)

/-- A normalized scale pass has precisely one work row. -/
noncomputable def bank {w : I → ℕ} (x : (i : I) → F → Dusk.Grain (w i)) (i : I) :=
  [(L.rows i).map (fun z => Dusk.mark (x i z))]

noncomputable def volume (w : I → ℕ) (i : I) := (L.rows i).length * (width L i+w i+1)

end KernelScaleBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

variable [Codec X]

theorem fits_pairBody (l : List (X × X)) (env : Env) (tail : Deck) :
    Fits (pairBody :: env) pairBody (pile 0 (send (consecutive l)) tail)
      (pile 0 (send l) tail) (200 * size l) := by
  induction l generalizing tail with
  | nil =>
    exact (fits_bit (c := give 0) (b := false) (fits_give false tail 0 _)).mono (by simp)
  | cons p l ih =>
    let G := pairBody :: env
    let x := send p.1
    let y := send p.2
    let s := send (consecutive l)
    have parkX := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide) x G
      (pile 0 (.fork y s) tail)
    rw [pile_comm 1 x tail 0 _ (by decide)] at parkX
    have restoreX := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide) x G
      (pile 0 y (pile 0 s tail))
    rw [pile_comm 1 x _ 0 y (by decide), pile_comm 1 x tail 0 s (by decide)] at restoreX
    have pair := fits_pack x y (pile 0 s tail) 0 G
    have parkPair := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (.fork x y) G (pile 0 s tail)
    rw [pile_comm 1 (.fork x y) tail 0 s (by decide)] at parkPair
    have recur := Fits.again0 (ih (pile 1 (.fork x y) tail))
    have restorePair := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (.fork x y) G (pile 0 (send l) tail)
    rw [pile_comm 1 (.fork x y) tail 0 _ (by decide)] at restorePair
    have prepend := fits_pack (.fork x y) (send l) tail 0 G
    have scan := restoreX.join (pair.join (parkPair.join (recur.join (restorePair.join prepend))))
    refine (fits_pair (parkX.join (fits_pair scan))).mono ?_
    simp only [x, y, Tree.count, size_cons, size_prod]
    simp only [size]
    omega

/-- Compile the stream scan that turns adjacent records into encoded pairs. -/
theorem packPairs : Task size (fun l : List (X × X) => send (consecutive l)) send := by
  refine ⟨.tie pairBody, 200, fun l env tail => ?_⟩
  exact (fits_pairBody l env tail).tie.mono (by omega)

end PairRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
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

noncomputable abbrev Header := (Tally × Tally) × (Tally × Tally) × Tally

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

noncomputable def header (u : U) : Header :=
  ((tally (L.rows u).length, tally (w u + 1)), KernelScaleBank.header L u)

noncomputable def layout : Layout U Header (List Dusk.Pair) where
  Row u := F → Dusk.Grain (w u)
  header := header L w
  store u r := (L.rows u).map fun z => Dusk.mark (r z)

/-- Charge one pass over the address field and the complete fixed-width record. -/
noncomputable def budget (u : U) := ((L.rows u).length+1)*(KernelScaleBank.width L u+w u+1)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridLeaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four normalized-plan leaves on encoded fixed-point rows

Mix and scale run the concrete guarded arithmetic commands. The two address
operations are supplied by the routing and recursive entry points. Each guard
is checked on the rows reaching that point in the program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code KernelPass PhysicalWalsh

variable {a : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

noncomputable abbrev Row (u : U) := (layout L w).Row u

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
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

/-- Leading zeroes are fixed by the ceiling binary logarithm of `n+1`. -/
noncomputable def binary (n : ℕ) : Bits.Word := Bits.phrase (Nat.clog 2 (n+1)) n

@[simp] theorem binary_value (n : ℕ) : Bits.value (binary n) = n := Bits.value_phrase (below_power _)

noncomputable abbrev Wire := (Tally × Tally × Tally) × Bits.Word × Bits.Word

noncomputable def wire (A : ℕ) (s : Shape) : Wire :=
  ((tally s.level, tally (grow A s.level), tally (s.w+1)), binary s.pref, binary s.suff)

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshContext
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the recursion descriptor across the fixed-grid plan

The header on the tape consists of the arithmetic shape rulers and the current
node's descriptor. An arithmetic instruction consumes the same rulers as before
and restores the descriptor. Address instructions receive the entire header so
that a child entry point can construct its new shape from physical data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshContext

open IntegerMultiplication Code KernelPass Space PhysicalWalsh
open PhysicalWalshGrid (Header Row )

variable {a i o : ℕ} {U F X D : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)

/-- The machine carries a compact description of its current recursive node. -/
noncomputable def routeLayout : Layout U (Header × D) (List Dusk.Pair) where
  Row := Row L w
  header u := (PhysicalWalshGrid.header L w u, desc u)
  store := (PhysicalWalshGrid.layout L w).store

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

variable [Codec D]

/-- The ordinary header and rows fit the grid area. The second header field is
charged once, in addition to the marker joining the two fields. -/
noncomputable def routeArena (u : U) := 20*(PhysicalWalshGrid.budget L w u+1) + size (desc u) + 1

end PhysicalWalshContext

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeEntry
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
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

noncomputable def dispatch (v : Wire × List Dusk.Pair) := (!v.1.1.1.isEmpty, v)

@[simp] theorem dispatch_wire (A : ℕ) (s : Shape) (r : List Dusk.Pair) :
    dispatch (wire A s,r) = (decide (0 < s.level), wire A s, r) := by
  cases h : s.level with
  | zero => simp [dispatch,wire,h,tally]
  | succ j => simp [dispatch,wire,h,tally_succ]

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing fixed-point records for a normalized butterfly

The input stream alternates the two operands of each butterfly. The program
packs the pairs, computes both signed branches, and broadcasts the supplied
scale and fractional-bit ruler to every output record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication IntegerMultiplication.Code FixedPoint

variable {I : Type*}
  (k : I → ℕ)

noncomputable def expand (p : Dusk.Pair × Dusk.Pair) : Dusk.Pair × Dusk.Pair :=
  (Dusk.gather p, Dusk.gather (p.1, Dusk.lower p.2))

theorem expandStream : Easy (fun xs : List (Dusk.Pair × Dusk.Pair) =>
    PairRows.consecutive (xs.map expand)) := by
  have h : Easy expand := by
    unfold expand
    exact Dusk.gather_easy.pair
      ((Easy.fst.pair (Easy.snd.compose Dusk.lower_easy)).compose Dusk.gather_easy)
  exact h.mapping.compose PairRows.unpackPairs

theorem size_map {A B : Type*} [Codec B] (f : A → B) (w : ℕ)
    (hw : ∀ a, size (f a) = w) (l : List A) : size (l.map f) = l.length * (w + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, hw, Nat.add_mul]; omega

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the complete odd-bit normalization header

The subroutine reads just the unary address width. It expands the two width
rulers, computes the dyadic reciprocal square root by integer arithmetic, and
returns the fractional ruler together with the signed complex coefficient.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

/-- A polynomial-time function on an encoded unary ruler. -/
noncomputable def makeHeader (l : Tally) : Grid.Orb :=
  (affineTally 70 1 l, invSqrtRecordWord (affineTally 70 1 l, affineTally 96 4 l, [false,true]))

theorem makeHeader_poly : Poly makeHeader := by
  have h₁ := (easyAffine 70 1).poly
  have h₂ := (easyAffine 96 4).poly
  exact h₁.pair ((h₁.pair (h₂.pair (IntegerMultiplication.Code.Poly.const (X := Tally) [false,true]))).compose invSqrtRecordWord_poly)

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running the rounded direct butterfly on adjacent tape records

The common scalar and binary-point ruler are supplied once. The pass emits
the two normalized branches consecutively, in address order. Scratch for a
single record operation can be reused after each pair of operands is consumed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

variable {I : Type}
  (k : I → ℕ)

theorem list_size_le {A : Type*} [Codec A] {w : ℕ} {l : List A}
    (h : ∀ a ∈ l, size a ≤ w) : size l ≤ l.length*(w+1)+1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hh := h x List.mem_cons_self
    simp only [size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end ButterflyTask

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

open DigitPacking Controlled SynchronizedPermutationBudget

/-- Both numerical capacity conditions hold at every later width, for any
literal reserves chosen in the enumerated tuple. -/
theorem boxRoom_of_cutoff {k lo hi : ℕ} (h : boxCutoff lo hi ≤ k) :
    8*SynchronizedPermutationBudget.width k ≤ k ∧ payloadBits lo k + payloadBits hi k ≤ k/4 := by
  let b := Nat.log 2 k
  change 2^(2246+4*(lo+hi)) ≤ k at h
  have hpos : 0 < k := (Nat.two_pow_pos _).trans_le h
  have hb : 2246+4*(lo+hi) ≤ b := Nat.le_log_of_pow_le (by decide) h
  have hc : Nat.clog 2 (k+1) ≤ b+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) k)
  have q := quadratic_dyadic (b := b) (by omega)
  have e : 2^b ≤ k := Nat.pow_log_le_self 2 hpos.ne'
  have fit (D : ℕ) (hd : D ≤ b) : D*Nat.clog 2 (k+1) ≤ k := (Nat.mul_le_mul hd hc).trans (q.trans e)
  have one : 1 ≤ Nat.clog 2 (k+1) := Nat.clog_pos (by decide) (by omega)
  constructor
  · have := fit 2240 (by omega)
    unfold SynchronizedPermutationBudget.width
    omega
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    unfold payloadBits
    calc
      _ = (4*(lo+hi))*Nat.clog 2 (k+1) := by ring
      _ ≤ k := fit _ (by omega)

/-- The small-position branch is used below this literal cutoff. At every larger
width each of the four position factors has the necessary reserve. -/
theorem position_reserves_of_cutoff {k lo hi : ℕ} (h : boxCutoff lo hi ≤ k) :
    payloadBits lo k + payloadBits hi k ≤ k/2-2 := by
  obtain ⟨room,reserves⟩ := boxRoom_of_cutoff h
  unfold SynchronizedPermutationBudget.width at room
  omega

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

noncomputable abbrev Switch (n : ℕ) := Fin (Nat.clog 2 (box n).length) × Bool × ℕ

variable {n : ℕ} (h : Directory n)

noncomputable def order (n : ℕ) (inv : Bool) : List (Switch n) :=
  CRTTable.switchOrder (box n).length (BoxScale.width (addressBits n)) inv

include h in
theorem fits (g : Fin (box n).length) : BoxFin.modulus (box n) g ≤ 2^CRTTable.axisWidth (box n) g :=
  (h.axisBounds _ (List.get_mem _ g)).2.2.2

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTStages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed table stages rendered in the original Dusk record order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

variable {n : ℕ} (h : Directory n)

noncomputable abbrev Packed (n : ℕ) (s : Switch n) :=
  CRTTable.Packed (BoxFin.modulus (box n)) (CRTTable.axisWidth (box n)) s.1.val

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One prepared forest of bounded physical CRT switch calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking

noncomputable def count (n : ℕ) := Nat.clog 2 (box n).length * (2*BoxScale.width (addressBits n))

theorem order_length (inv : Bool) (n : ℕ) : (order n inv).length = count n :=
  CRTTable.switchOrder_length _ _ _

end FixedCandidate.CRTStream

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

theorem payload_le {degree Q B m : ℕ} (low : payloadBits degree Q ≤ B) :
    2^(payloadBits degree Q)*m ≤ pack B m :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) low)

theorem polynomial_le_pack {degree scale Q B m : ℕ} (hs : scale ≤ Q) (hm : 0 < m)
    (low : payloadBits degree Q ≤ B) : (scale+1)^degree ≤ pack B m :=
  (Nat.pow_le_pow_left (Nat.succ_le_succ hs) degree).trans
    ((payload_capacity _ _ _ hm).trans (payload_le low))

theorem metadata_le_volume {scale Q e R N B m : ℕ} (hs : scale ≤ Q) (hm : 0 < m)
    (low : payloadBits e Q ≤ B) : max (2^R) (2^N)*(scale+1)^e ≤ volume R N B m := by
  have groups : max (2^R) (2^N) ≤ 2^R*2^N := max_le
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  rw [←rows_volume, rowWidth, ←Nat.mul_assoc]
  exact Nat.mul_le_mul groups (polynomial_le_pack hs hm low)

end PhysicalWalsh.XorReserve

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetVolume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging packed row headers and setup to the full permutation stream

The high, middle, and low address fields have widths `A`, `n`, and `B`.
Packing the low field gives each leaf width `2^B * R`. The reserve is chosen
after the fixed program's polynomial degrees for setup and headers are known.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

/-- A polynomial bound on the per-row time factor fits in the number of rows. -/
theorem rowFactor_le {factor f A k : ℕ} (hf : factor ≤ (k+1)^f)
    (high : payloadBits f k ≤ A) : factor ≤ 2^A := by
  have cap : (k+1)^f ≤ 2^(payloadBits f k) := by
    simpa using payload_capacity f k 1 (by decide)
  exact hf.trans (cap.trans (Nat.pow_le_pow_right (by decide) high))

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetRate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The guard, row clock, and physical volume of a synchronized permutation batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open IntegerMultiplication Packed Controlled

theorem row_rate {k h : ℕ} {ρ : ℝ} (hh : h ≤ k) (hρ : 0 ≤ ρ) :
    2*((h:ℝ)+1)^ρ ≤ rowFactor k ρ := by
  have le : (h:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hh
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) le hρ) (by norm_num)).trans
    (Nat.le_ceil _)

theorem row_factor_time (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (rowFactor k ρ : ℝ) + 1 ≤ 4*((k:ℝ)+1)^ρ := by
  have h := (Nat.ceil_lt_add_one (a := 2*((k:ℝ)+1)^ρ) (by positivity)).le
  have pos : 1 ≤ ((k:ℝ)+1)^ρ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hρ
  unfold rowFactor
  linarith

theorem row_factor_high {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ : ρ ≤ 1) :
    rowFactor k ρ ≤ 2^(payloadBits 2 k) := by
  apply Controlled.rowFactor_le (f := 2) (A := payloadBits 2 k) _ le_rfl
  apply Nat.ceil_le.mpr
  have one : 1 ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have major := Real.rpow_le_rpow_of_exponent_le one hρ
  simp only [Real.rpow_one] at major
  have two : (2:ℝ) ≤ k+1 := by exact_mod_cast Nat.succ_le_succ hk
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right two (show 0 ≤ (k:ℝ)+1 by positivity)]

/-- Actual arithmetic inputs to the sparse repair of a guarded XOR. -/
theorem sparse_of_fits {k b : ℕ} (fit : (b+1)*guardWidth k ≤ k) :
    (3*cap b (guardWidth k-1) 0+1)*(32*b) ≤ 2^(Packed.width (guardWidth k-1) 0) := by
  have pos : 0 < guardWidth k := by unfold guardWidth; omega
  have eq : Packed.width (guardWidth k-1) 0 = guardWidth k := by unfold Packed.width; omega
  have count : b ≤ k :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans fit)
  change (3*((b+1)*Packed.width (guardWidth k-1) 0)+1)*(32*b) ≤ _
  rw [eq]
  exact guardWidth_pays fit count

end SynchronizedPermutationBudget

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
open SynchronizedPermutationBudget (rowFactor row_factor_time)

/-- An upper bound for both the physical guard stride and the widest axis. -/
noncomputable def stride (k : ℕ) := max (Controlled.guardWidth k) (BoxScale.width k)

/-- One quarter of the address bits is available even after retaining every
external control of the balanced node layer. -/
noncomputable def batches (k : ℕ) := Controlled.batchCount (CoprimeBox.box k).length k 4 (stride k)

/-- Forward position preparation, the mask stage, reverse position routing,
and a linear row-copy allowance. -/
noncomputable def batchClock (ρ : ℝ) (k V : ℕ) : ℕ :=
  V * (2*(positionFactor ρ k+1) + (rowFactor k ρ+1) + 1)

/-- Each stage permits a polynomial amount of setup for each batch. The extra
batch allowance covers the stage's initial and final copies. -/
noncomputable def stageClock (ρ : ℝ) (deg n : ℕ) :=
  let k := addressBits n
  (batches k + 1) * (batchClock ρ k (volume n) + (k+1)^deg)

/-- This is the literal clock returned by executing the fixed-candidate CRT
forest with the bounded native bit-row command at each switch stage. -/
noncomputable def routeClock (ρ : ℝ) (deg n : ℕ) :=
  CRTStream.count n * (stageClock ρ deg n + n) + n

theorem stride_bound (k : ℕ) : stride k ≤ 20*L k := by
  have h : Nat.clog 2 k ≤ Nat.clog 2 (k+1) := Nat.clog_mono_right 2 (Nat.le_succ k)
  simp only [stride, max_le_iff, Controlled.guardWidth, BoxScale.width, L]
  omega

theorem eventually_room : ∀ᶠ k : ℕ in atTop, 8*4*stride k ≤ k := by
  filter_upwards [Controlled.eventually_clog_fits 1280,eventually_ge_atTop (1:ℕ)] with k h hk
  have pos := Nat.clog_pos (by decide : 1 < 2) (show 1 < k+1 by omega)
  have hs := stride_bound k
  unfold L at hs; omega

/-- For any fixed pair of reserve degrees, a sufficiently large actual box
has room for the batch guards, both reserves, and the external CRT controls
at every depth. -/
theorem eventually_layout_room (low high : ℕ) :
    ∀ᶠ k in atTop, 8*4*stride k ≤ k ∧ payloadBits low k + payloadBits high k ≤ k/16 ∧
      ∀ t, ((CRTTree.controls t (CoprimeBox.box k)).map Prod.fst).sum + k/4 ≤ k := by
  obtain ⟨K, valid⟩ := CoprimeBox.eventually_valid
  filter_upwards [eventually_room,Controlled.eventually_batch_reserves 4 low high,
    Controlled.eventually_clog_fits 40,eventually_ge_atTop K] with k room res wide hk
  refine ⟨room, res.2.trans (by omega), fun t => ?_⟩
  have hlog := Nat.clog_mono_right 2 (show k ≤ k+1 by omega)
  have half : 2*BoxScale.width k ≤ k := by unfold BoxScale.width; omega
  have frac := CRTTree.controlFraction (valid k hk) t half
  omega

theorem axis_count {k : ℕ} (valid : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k)) :
    (CoprimeBox.box k).length ≤ k := by
  apply le_trans _ valid.widthSum.le
  simpa only [List.length_map] using length_le_sum ((CoprimeBox.box k).map Prod.fst)
    (fun j hj => by obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj; exact (valid.axisBounds _ hq).1)

theorem pass_count {n : ℕ} (valid : Directory n) (room : 8*4*stride (addressBits n) ≤ addressBits n) :
    (CRTStream.count n+1)*(batches (addressBits n)+2) ≤
      (41*1282)*(1+Nat.clog 2 (addressBits n+1))^3 := by
  let k := addressBits n
  have hd := axis_count valid
  have levels : Nat.clog 2 (box n).length ≤ Nat.clog 2 (k+1) := Nat.clog_mono_right 2 (hd.trans (Nat.le_succ _))
  have width : Nat.clog 2 k ≤ Nat.clog 2 (k+1) := Nat.clog_mono_right 2 (Nat.le_succ k)
  have hs := stride_bound k
  have pos : 0 < stride k := by
    unfold stride Controlled.guardWidth; omega
  have hb : batches k ≤ 16*4*stride k := Controlled.batch_count_le (j:=4) (g:=stride k) (by decide) pos hd room
  have levels' : Nat.clog 2 (box n).length ≤ L k := by unfold L; omega
  have width' : 2*BoxScale.width k ≤ 40*L k := by unfold BoxScale.width L; omega
  have hn : CRTStream.count n+1 ≤ 41*(L k)^2 := by
    have h := Nat.mul_le_mul levels' width'
    change Nat.clog 2 (box n).length * (2*BoxScale.width k) + 1 ≤ _
    have hlo : 1 ≤ (L k)^2 := Nat.one_le_pow _ _ (by unfold L; omega)
    nlinarith only [h,hlo]
  have hbatch : batches k+2 ≤ 1282*L k := by
    have hlo : 1 ≤ L k := by unfold L; omega
    omega
  exact (Nat.mul_le_mul hn hbatch).trans (by change _ ≤ (41*1282)*(L k)^3; ring_nf; rfl)

/-- Concrete bound on a full preparation-mask-restoration pass. -/
theorem batch_charge (k V : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((batchClock ρ k V + V : ℕ) : ℝ) ≤ 14*(V:ℝ)*positionRate ρ k := by
  have hp := positionFactor_time hρ k
  have hm := row_factor_time k hρ
  have one := one_le_positionRate hρ k
  have major : ((k:ℝ)+1)^ρ ≤ positionRate ρ k := by
    unfold positionRate; push_cast
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 (k + 1))])
  unfold batchClock
  push_cast
  have f : 2*((positionFactor ρ k:ℝ)+1)+((rowFactor k ρ:ℝ)+1)+1+1 ≤ 14*positionRate ρ k := by
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) V)]

theorem clock_bound {ρ : ℝ} (deg : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (setup : (addressBits n+1)^deg ≤ volume n) :
    routeClock ρ deg n ≤ (CRTStream.count n+1)*(batches (addressBits n)+2)*
      (batchClock ρ (addressBits n) (volume n)+volume n) := by
  let V := volume n
  let B := batchClock ρ (addressBits n) V
  let b := batches (addressBits n)
  have hv : n ≤ V := input_le_volume hn
  have hs : stageClock ρ deg n + n ≤ (b+2)*(B+V) := by
    calc
      _ ≤ (b+1)*(B+V) + (B+V) := by
        unfold stageClock; dsimp only
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left setup _)) (by omega)
      _ = _ := by ring
  calc
    _ ≤ CRTStream.count n*((b+2)*(B+V)) + (b+2)*(B+V) := by
      unfold routeClock
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hs)
        (hv.trans ((by omega : V ≤ B+V).trans (Nat.le_mul_of_pos_left _ (by omega))))
    _ = _ := by ring

/-- The padded array costs four logarithmic factors in the address width:
three from the complete batch count, and one from position routing. -/
theorem routeClock_integerBudget {ρ : ℝ} (hρ : 0 ≤ ρ) (deg : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (routeClock ρ deg n : ℝ) ≤ integerBudget C 0 ρ 4 0 n := by
  let b : ℝ := 2 + (Real.log 2)⁻¹
  let G : ℝ := 41*1282
  have hb : 0 < b := by dsimp [b] <;> positivity
  obtain ⟨cut, valid⟩ := CoprimeBox.eventually_valid
  refine ⟨G*14*202*b^4,by dsimp [G] <;> positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),addressBits_tendsto_atTop.eventually_ge_atTop cut,
    addressBits_tendsto_atTop.eventually eventually_room,setup_fits deg] with n hn hvalid room setup
  let k := addressBits n
  have hk : 1 ≤ k := by
    have := width_pos hn; have := width_le_twice_addressBits hn; dsimp [k]; omega
  have vr : (volume n:ℝ) ≤ 202*((capacity n:ℝ)*k) := by exact_mod_cast volume_le n hk
  have hr := clock_bound (ρ:=ρ) deg hn setup
  have count := pass_count (valid _ hvalid) room
  have hc : (routeClock ρ deg n:ℝ) ≤ (G*(L k:ℝ)^3) * (batchClock ρ k (volume n)+volume n:ℕ) := by
    dsimp only [G]
    exact_mod_cast hr.trans (Nat.mul_le_mul_right _ count)
  let log := 1+Real.log (2+(k:ℝ))
  have one : 1 ≤ log := PhysicalWalshNode.RouterClock.one_le_logWidth k
  have l : (L k:ℝ) ≤ b*log := by
    have cl := PhysicalWalshNode.RouterClock.clog_logWidth k
    unfold PhysicalWalshNode.RouterClock.logWidth at cl
    unfold L; push_cast; dsimp only [b,log]; linarith only [cl,one]
  calc
    _ ≤ (G*(L k:ℝ)^3) * (14*(volume n:ℝ)*positionRate ρ k) :=
      hc.trans (mul_le_mul_of_nonneg_left (batch_charge k _ hρ) (by dsimp [G] <;> positivity))
    _ ≤ (G*(b*log)^3) * (14*(202*((capacity n:ℝ)*k))*((b*log)*(1+(k:ℝ))^ρ)) := by
      unfold positionRate
      rw [show ((1+Nat.clog 2 (k+1):ℕ):ℝ) = (L k:ℝ) by rfl,
        Nat.cast_add_one, add_comm (k:ℝ) 1]
      gcongr
    _ = _ := by simp only [integerBudget, zero_mul, add_zero]; dsimp [log,k] <;> ring

/-- Each fixed routing exponent below the target exponent yields one uniform
bound in the operand length, in either routing direction. -/
theorem routeClock_asymptotic {ρ γ : ℝ} (hρ : 0 ≤ ρ) (gap : ρ < γ) (deg : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (routeClock ρ deg n:ℝ) ≤ K*n*logScale n^γ := by
  obtain ⟨C,hC,clock⟩ := routeClock_integerBudget hρ deg
  obtain ⟨K,hK,h⟩ := eventually_integerBudget_le hC.le (le_refl 0) hρ gap 4 0
  exact ⟨K,hK,clock.and h |>.mono fun _ p => p.1.trans p.2⟩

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
open SynchronizedPermutationBudget (rowFactor)

/-- The local control list contains the nonswitched ports of only the
selected axes. The estimate also works when a bit index exceeds a width. -/
theorem localSlots_le {k b n : ℕ} {box : List (ℕ × ℕ)}
    (hb : BoxShape.Valid k (BoxScale.width k) box)
    (sel : Fin b → Fin (targetOrder box.length n).length) (j : ℕ) :
    (localSlots (axisWidth box) sel j).length ≤ b*stride k := by
  let w := axisWidth box
  change ((List.ofFn (Chosen sel)).sigma (fun g => (List.finRange (w g)).eraseIdx j)).length ≤ _
  simp only [List.sigma,List.length_flatMap,List.length_map,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin b, stride k := by
      apply Finset.sum_le_sum
      intro q _
      have le := (List.eraseIdx_sublist (List.finRange (w (Chosen sel q))) j).length_le
      rw [List.length_finRange] at le
      exact le.trans ((hb.axisBounds _ (List.get_mem box (Chosen sel q))).2.1.trans (le_max_right ..))
    _ = _ := by simp

/-- The prefix occupies all remaining physical bits after both guarded
chunks and the collapsed low payload. -/
noncomputable def nativePrefix (k b low : ℕ) : ℕ :=
  k - (low + 2*((b+1)*Controlled.guardWidth k))

/-- If a regime scale is polynomial in the original address width, a fixed
increase of the low-reserve degree pays its payload condition. -/
theorem payload_of_polynomial_scale {D Q pow k : ℕ} (hk : 1 ≤ k) (hQ : Q ≤ (k+1)^pow) :
    payloadBits D Q ≤ payloadBits (D*(pow+1)) k := by
  have grow : (k+1)^pow + 1 ≤ (k+1)^(pow+1) := by
    rw [pow_succ]
    have p : 1 ≤ (k+1)^pow := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left ((k+1)^pow) hk]
  have powBound := Nat.pow_le_pow_left (Nat.le_pow_clog (b:=2) (by decide) (k+1)) (pow+1)
  have clog : Nat.clog 2 (Q+1) ≤ (pow+1)*Nat.clog 2 (k+1) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm, Nat.pow_mul]
    exact (Nat.succ_le_succ hQ).trans (grow.trans powBound)
  simpa only [payloadBits,Nat.mul_assoc] using Nat.mul_le_mul_left D clog

end FixedCandidate.CRTBudget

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

noncomputable abbrev Cap (k : ℕ) := blocksPerBatch k 4 (CRTBudget.stride k)

end FixedCandidate.CRTDispatch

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

theorem which_lt {d depth k : ℕ} (pos : 0 < Cap k) (r : TargetIndex d depth) :
    which d depth (Cap k) r < batchCount d k 4 (CRTBudget.stride k) := by
  let ord := (targetRank d depth).symm r
  have sz : (targetOrder d depth).length ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun i => targetAxis d depth (targetRank d depth i))
      ((targetAxis_injective d depth).comp (targetRank d depth).injective)
  exact ((batchAddress (j := 4) (g := CRTBudget.stride k) pos) (⟨ord.val,ord.isLt.trans_le sz⟩ : Fin d)).1.isLt

variable {box : List (ℕ × ℕ)} {k depth j β : ℕ}

noncomputable abbrev selection (box : List (ℕ × ℕ)) (depth k j β : ℕ) :=
  selectBlock (Cap k) β j (targetWidth box depth)

theorem selection_wide (q) : j < axisWidth box (Native.Chosen (selection box depth k j β) q) :=
  ((range_iff (Cap k) β j (targetWidth box depth) _).mp ⟨q,rfl⟩).2

theorem selection_batch (q) : which box.length depth (Cap k)
    (targetRank _ _ (selection box depth k j β q)) = β := by
  simpa [which] using ((range_iff (Cap k) β j (targetWidth box depth) _).mp ⟨q,rfl⟩).1

theorem selection_covers (r : TargetIndex box.length depth) (bin : which box.length depth (Cap k) r = β)
    (wide : j < axisWidth box (targetAxis _ _ r)) :
    ∃ q, targetRank _ _ (selection box depth k j β q) = r := by
  let e := targetRank box.length depth
  have width : j < targetWidth box depth (e.symm r) := by simpa [targetWidth,e] using wide
  obtain ⟨q,hq⟩ := (range_iff _ _ _ _ _).mpr ⟨bin,width⟩
  exact ⟨q,(congrArg e hq).trans (e.apply_symm_apply r)⟩

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the complete ordered CRT sweep from a varying physical stage program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking EffectiveBoundedTask

variable {P : Type} [Primcodable P] {I : P → Type}

/-- Retain the emitted executable and its common register bound when the size
estimates are weakened by constants that can vary with the candidate. -/
theorem familyBound {t s t' s' : ∀ p, I p → ℕ} {u v : ∀ p, I p → Tree}
    (f : Family t s u v) (T S : P → ℕ)
    (ht : ∀ p i, t p i+1 ≤ T p*(t' p i+1)) (hs : ∀ p i, s p i+1 ≤ S p*(s' p i+1)) :
    Family t' s' u v := by
  obtain ⟨c,R,e,r,h⟩ := f
  exact ⟨c,R,e,r,fun p => ⟨(h p).1,(h p).2.bound (T p) (S p) (ht p) (hs p)⟩⟩

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coverage of the fixed-candidate CRT half-stage directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking CRTTable

/-- The batch containing the target ordinal is present in the physical directory. -/
theorem targetBatch_lt {u : ℕ} (hcap : 0 < CRTDispatch.Cap (addressBits u)) (s : Switch u)
    (r : TargetIndex (box u).length s.1.val) :
    ((targetRank (box u).length s.1.val).symm r).val / CRTDispatch.Cap (addressBits u) <
      CRTBudget.batches (addressBits u) := by
  exact CRTDispatch.which_lt hcap r

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageModel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape boundaries of the batches within one physical CRT half-stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Half
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

noncomputable abbrev which {u : ℕ} (s : Switch u) :=
  CRTDispatch.which (box u).length s.1.val (CRTDispatch.Cap (addressBits u))

noncomputable abbrev widths {u : ℕ} (s : Switch u) (r : CRTTable.TargetIndex (box u).length s.1.val) :=
  CRTTable.axisWidth (box u) (CRTTable.targetAxis _ _ r)

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidthRestore
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restoring a compact header across an affine pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code Space GeneratorSyntax CommonRegisters

/-- Clone just the leading header into register one. The running command
receives the original header and stream while its saved deck carries the copy. -/
noncomputable def parkHeader : Cmd := splitRoot 0 (fun _ => .pass) ((clone 0 1 2).join (pack 0))

noncomputable def returnHeader : Cmd := (move 1 0 2).join (pack 0)

noncomputable def restoring (c : Cmd) : Cmd := parkHeader.join (c.join returnHeader)

noncomputable def restoreUsage (h x y : Tree) (u : Usage) : Usage :=
  let before := 45*h.count+7
  let after_ := 42*h.count+3
  ⟨before + (u.time + after_ + 2) + 2,
    max ((Tree.fork h x).count + before) (max (h.count+u.space) (h.count+y.count+after_)),
    max (before+1) (max (u.depth+1) after_)⟩

theorem restoring_bounded (c : Cmd) (h x y : Tree) (u : Usage)
    (env : Env) (child : ∀ d b, DeckCap b d →
      BoundedFits env c (pile 0 (.fork h x) d) (pile 0 y d)
        u.time (b+u.space) u.depth)
    (d : Deck) (base : ℕ) (ok : DeckCap base d) :
    let v := restoreUsage h x y u
    BoundedFits env (restoring c) (pile 0 (.fork h x) d) (pile 0 (.fork h y) d)
      v.time (base+v.space) v.depth := by
  let v := restoreUsage h x y u
  have run := child (pile 1 h d) _ (ok.pile 1 h)
  have park : Fits env parkHeader (pile 0 (.fork h x) d) (pile 0 (.fork h x) (pile 1 h d))
      (45*h.count+7) := by
    have cl := fits_clone (i:=0) (j:=1) (u:=2) (by decide) (by decide) (by decide) h env (pile 0 x d)
    rw [← pile_comm 0 x d 1 h (by decide)] at cl
    exact fits_pair (cl.join (fits_pack h x _ 0 env))
  have release : Fits env returnHeader (pile 0 y (pile 1 h d)) (pile 0 (.fork h y) d)
      (42*h.count+3) := by
    rw [pile_comm 0 y d 1 h (by decide)]
    exact (fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) h env _).join (fits_pack ..)
  have p := BoundedFits.of_fits park (cap:=base+v.space) (depth:=45*h.count+7)
    (fun j => by
      have sz := ok.pile 0 (.fork h x) j
      have lo : (Tree.fork h x).count + (45*h.count+7) ≤ v.space := le_max_left ..
      omega) le_rfl
  have r := BoundedFits.of_fits release (cap:=base+v.space) (depth:=v.depth)
    (fun j => by
      have sz := ((ok.pile 1 h).pile 0 y) j
      have lo : h.count+y.count+(42*h.count+3) ≤ v.space := (le_max_right ..).trans (le_max_right ..)
      omega) ((le_max_right ..).trans (le_max_right ..))
  have enough : base + h.count + u.space ≤ base + v.space := by
    have a : h.count + u.space ≤ v.space := (le_max_left ..).trans (le_max_right ..)
    omega
  exact p.join ((run.mono le_rfl enough le_rfl).join r ((le_max_left ..).trans (le_max_right ..)))
    (le_max_left ..)

theorem effective_restoring {X : Type} [Primcodable X] {p : X → Cmd} (h : Effective ltr p) :
    Effective ltr fun x => restoring (p x) :=
  (effective_const ltr parkHeader).join (h.join (effective_const ltr returnHeader))

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSpelling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

noncomputable def spelling (x : Tree) := x.spell.map GeneratorSyntax.ltr

@[simp] theorem spelling_fork (u v : Tree) :
    spelling (.fork u v) = 2 :: spelling u ++ spelling v := by
  simp only [spelling,Tree.spell,List.map_cons,List.map_append]
  rfl

@[simp] theorem spelling_nil : spelling (.atom false) = [0] := rfl

end InterchangeROMTable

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

open IntegerMultiplication KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelComputableDyadic

set_option maxHeartbeats 900000

noncomputable def raw (t : Entry) : KernelComputableDyadic.Code :=
  t.1.1.2.2.getD (t.1.2 * arg t.1.1 0 + t.2) KernelComputableDyadic.zero

noncomputable def coeff (op : Op) (b : Fin (arg op 1)) (a : Fin (arg op 0)) : Coefficient :=
  KernelComputableDyadic.coefficient (raw ((op,b.val),a.val))

noncomputable def prefixDenom (r : Row) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (raw (r,n)).2 (prefixDenom r n)

noncomputable def rowDenom (r : Row) : ℕ := prefixDenom r (arg r.1 0)

noncomputable def rowCoeff (r : Row) (j : Fin (arg r.1 0)) : Coefficient :=
  KernelComputableDyadic.coefficient (raw (r,j.val))

noncomputable def negative (t : Entry) : Prop := (raw t).1.1 < (raw t).1.2

noncomputable instance instDecidableNegative (t : Entry) : Decidable (negative t) := Nat.decLt _ _

noncomputable def weightMagnitude (t : Entry) : ℕ :=
  let u := (raw t).1
  (u.1 - u.2 + (u.2 - u.1)) * 2^(rowDenom t.1 - (raw t).2)

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixScalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the one-by-one marked dyadic product -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelEffectiveFamily RegisterSelect Filter

noncomputable def singleton (c : KernelComputableDyadic.Code) : Op := (0,[1,1],[c])

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the exact command emitted by the prefix compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelPass.ComputableSyntax

variable {X U H R : Type}
  {m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U}
  [Codec H]
  [Codec R]
  {l : Layout U H R}
  {u : X → U}

/-- Correctness for the actual reached inputs of a decoded plan, including its
range guard and its exact coefficient of the child execution time. -/
noncomputable def Implements {A : ℕ} (f : Ops A l) (G : Guards A l) (m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U) (u : X → U)
    (p : Packed A) (cmd : Cmd) : Prop := ∀ x : ∀ t, Rows l (u t) p.i,
    (∀ t, Ready f G p.plan (u t) (x t)) →
    Runs cmd m p.plan.calls u (fun t => send (packet l (u t) (x t)))
      (fun t => send (packet l (u t) (f.applyPlan p.plan (u t) (x t))))

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcodeCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective bounded iteration of a native address opcode on the spectator rows

The actual native command is the sole varying argument of the row interpreter.
The header/gather and collection commands are chosen on the joint input type.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled Controlled.PositionProgram XorReserve NamedPacked
open CommonRegisters GeneratorSyntax Filter PositionRows

noncomputable def opcodeCmd (pre post native : Cmd) : Cmd := (pre.join (RowCommandScan.scanCmd native)).join post

theorem opcodeCmd_effective (pre post : Cmd) {I : Type} [Primcodable I] {native : I → Cmd}
    (hn : Effective ltr native) : Effective ltr (fun i => opcodeCmd pre post (native i)) :=
  ((effective_const _ pre).join (RowCommandScan.effective hn)).join (effective_const _ post)

theorem opcodeCmd_within (pre post : Cmd) : ∀ᶠ R : ℕ in atTop, ∀ n, Within R n → Within R (opcodeCmd pre post n) := by
  filter_upwards [RegisterSelect.within_eventually pre,RegisterSelect.within_eventually post,RowCommandScan.within]
    with R hp hq hn
  exact fun n h => ⟨⟨hp,hn n h⟩,hq⟩

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential digit operations for a fenced attempt

The chunk addresses and widths travel on tape as unary cursors. Each operation
uses one fixed P192 program for every cursor length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkArithmetic

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Read a little-endian operand starting at the supplied offset. Return
exactly the requested width, in the external multiplier's MSF order. -/
noncomputable def extract (p : Tally × Tally × Word) : Word :=
  (resize (p.2.1, (cutLists (p.1, p.2.2)).2)).reverse

/-- Add an MSF product at a runtime bit shift to a fixed-width LE accumulator. -/
noncomputable def accumulate (p : Tally × Word × Word) : Word :=
  resize (ruler p.2.2, add (p.2.2, shift (p.1, p.2.1.reverse)))

end ChunkArithmetic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

noncomputable def program (d : Driver) (callee : Cmd) : Phase → Cmd
  | .load => d.load
  | .test => d.test
  | .prepare => d.prepare
  | .digit => callee.rename Nat.succ
  | .collect => d.collect
  | .emit => d.emit

end ChunkControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkLoop
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row-major multiplication using a common pair of unary cursors

The accumulator width stays fixed. Each loop body makes one call to a
short multiplier on MSF words extracted from the two little-endian operands.
The iterator below describes the data at successive call boundaries.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkLoop

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkCursor ChunkArithmetic

noncomputable abbrev Operands := Word × Word
noncomputable abbrev State := Cursor × Word

/-- Construct the two arguments to the short multiplier. -/
noncomputable def query (p : Operands × State) : Operands :=
  let c := p.2.1
  (extract (c.1.2,c.2.2.1,p.1.1), extract (c.2.1.2,c.2.2.1,p.1.2))

noncomputable def update (p : State × Word) : State :=
  let c := p.1.1
  (advance c, accumulate (c.1.2 ++ c.2.1.2, p.2, p.1.2))

/-- Pure semantics of a single call bracketed by the linear stack programs. -/
noncomputable def step (shortMul : Operands → Word) (w : Operands) (s : State) : State :=
  update (s, shortMul (query (w,s)))

/-- The additive contribution of digit pair `i,j`. -/
noncomputable def term (w : Operands) (u i j : ℕ) : ℕ :=
  let b := 2 ^ u
  Uniform.chunkDigit b (value w.1) i * Uniform.chunkDigit b (value w.2) j * b ^ (i+j)

/-- Correctness is only required on the particular common digit width. -/
noncomputable def ExactAt (shortMul : Operands → Word) (u : ℕ) : Prop :=
  ∀ a b : Word, a.length = u → b.length = u → bitValue (shortMul (a,b)) = bitValue a * bitValue b

end ChunkLoop

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkTask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single costed program for variable dyadic splits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop

/-- A pair of raw MSF operands and a permissible split exponent. The proofs are
ghost parameters of the costed specification and have no runtime encoding. -/
structure Input where
  x : Word
  y : Word
  k : ℕ
  same : y.length = x.length
  fits : 2^k ≤ x.length

namespace Input

noncomputable abbrev n (p : Input) := p.x.length
noncomputable abbrev r (p : Input) := 2 ^ p.k
noncomputable abbrev u (p : Input) := Uniform.chunkWidth p.n p.r
noncomputable abbrev operands (p : Input) : Operands := (p.x.reverse, p.y.reverse)
noncomputable abbrev count (p : Input) := p.r * p.r

noncomputable def state (p : Input) (m : Operands → Word) (t : ℕ) : ChunkLoop.State :=
  (step m p.operands)^[t] (ChunkCursor.atPair p.r p.u 0 0, List.replicate (2*p.n) false)

noncomputable abbrev bundle (p : Input) (m : Operands → Word) (t : ℕ) := (p.operands, p.state m t)

end Input

/-- A short-call program is required only on positive equal-width operand pairs. -/
noncomputable abbrev EqualWords := {w : Operands // w.1.length = w.2.length ∧ 0 < w.1.length}

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

noncomputable abbrev Bundle := Operands × ChunkLoop.State

noncomputable def input (p : Input) := (send (tally p.k, (p.x,p.y))).spell
noncomputable def record (m : Operands → Word) (p : Input) (t : ℕ) := (send (p.bundle m t)).spell
noncomputable def digitQuery (m : Operands → Word) (p : Input) (t : ℕ) := query (p.bundle m t)
noncomputable def digitReply (m : Operands → Word) (p : Input) (t : ℕ) := m (digitQuery m p t)
noncomputable def output (m : Operands → Word) (p : Input) := (send (p.state m p.count).2.reverse).spell

noncomputable def frame (b : Bundle) (q : Tree) : Reg Ltr :=
  Function.update (raw (send b).spell) 1 q.spell

/-- Stack layouts and actual register-program cost of each controller call. -/
structure Calls (load test prepare collect emit : Cmd) (C : ℕ) (m : Operands → Word)
    (p : Input) (result : List Ltr := output m p) : Prop where
  load_run : Runs load (C*(p.n+1)) (raw (input p)) (raw (record m p 0))
  test_run : ∀ t ≤ p.count, Runs test (C*(p.n+1)) (raw (record m p t))
    (raw (.bit (decide (t=p.count)) :: record m p t))
  prepare_run : ∀ t < p.count, Runs prepare (C*(p.n+1)) (raw (record m p t))
    (frame (p.bundle m t) (send (digitQuery m p t)))
  collect_run : ∀ t < p.count, (digitReply m p t).length = 2*p.u →
    Runs collect (C*(p.n+1)) (frame (p.bundle m t) (send (digitReply m p t)))
      (raw (record m p (t+1)))
  emit_run : Runs emit (C*(p.n+1)) (raw (record m p p.count)) (raw result)

end ChunkPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Variable-split multiplication as a physical subroutine

The split exponent is an input of the program. The same program implements all
permitted shapes for a given digit multiplier, including ceiling division of
the operand width, preparation of each digit pair, shifted addition, and output
conversion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop

noncomputable def answer (m : Operands → Word) (p : Input) := (p.state m p.count).2.reverse

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea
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

noncomputable def released : TM.Rule (Data p) (Control p) (Index p) :=
  SM.complete (zeroStack (UnitSites p)) (Prog.compile (UnitSites p))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

variable {R : ℕ} (hR : 0 < R)

noncomputable def paddedRule (p : Prog A) (hp : CommonRegisters.Within R p) :
    TM.Rule (Data p) (Control p) (Option (Option (Fin R))) :=
  CommonTapes.rule (CommonRegisters.indexEmbedding hR hp) (released p)

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

/-- The digit rule operates directly on literal four-letter tapes, including input
expansion, physical head alignment and output compaction. -/
noncomputable def digitMachine {R : ℕ} (hR : 0 < R) (p : Cmd) (bound : CommonRegisters.Within R p) :
    TM.Rule Public.Letter (DigitControl R p) (DigitIndex R) :=
  let a := dataNum ltrNumbering p
  let bit := fun b => symbol p (.bit b)
  Pipeline.sourceMachine (blockCode ltrNumbering p) bit (symbol p .sep)
    (Generator.PublicProgram.decode a bit) (fixedInput hR) none (paddedRule hR p bound) (entry p)

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxMultiplication
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective raw-tape interfaces for named multiplication bodies

The time and space certificates refer to the same command whose syntax is
emitted. The two fixed interfaces use only register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code Space CommonRegisters

noncomputable def multiplyWrap (p : Cmd) : Cmd := Schoolbook.loadCmd.join (p.join Schoolbook.unloadCmd)

open _root_.OAI.Computability.IntegerMultiplication.Interface (inList)
open _root_.OAI.Computability.IntegerMultiplication.Interface (go)
open _root_.OAI.Computability.IntegerMultiplication.Interface (codeX)
open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (outList)

theorem within_inList {R : ℕ} (hR : 0 < R) {a b : Cmd} (ha : Within R a) (hb : Within R b) :
    Within R (inList a b) := by
  refine ⟨hR,?_⟩
  rintro (_ | (b | _ | _)) <;> simp [Within,hR,ha,hb]

theorem within_multiplyWrap {R : ℕ} (hR : 0 < R) {p : Cmd} (hp : Within R p) :
    Within R (multiplyWrap p) := by
  refine ⟨?_,hp,?_⟩
  · unfold Schoolbook.loadCmd go
    refine ⟨?_,hR⟩
    apply within_inList hR _ (by trivial)
    exact ⟨within_inList hR (by trivial) hR,hR⟩
  · change Within R outList
    refine ⟨hR,?_⟩
    rintro (_ | (b | _ | _)) <;> refine ⟨hR,?_⟩ <;> try trivial
    refine ⟨hR,?_⟩
    rintro (_ | (b | _ | _)) <;> simp [Within,hR]

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigitArenaBody
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication bodies with a width-dependent space allowance -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code Space

/-- The command is fixed while the allowed space and running time may each
depend on the common operand length. -/
noncomputable def ArenaBody (p : Cmd) (T S : ℕ → ℕ) (C : ℕ) (z : MultiplicationInput → List Bool) : Prop :=
  ∀ i env r base, (∀ j, (letters r j).length ≤ base) →
    BoundedFits env p (pile 0 (send i.operands) r) (pile 0 (send (z i)) r)
      (C*(T i.width+1)) (base+C*(S i.width+1)) (C*(S i.width+1))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective map on a forest with an elementwise promise

The command parks the unprocessed head in register one and maps the tail.
It then restores the head and calls the callback with the completed tail
still parked beneath it. Both transports therefore cost time proportional
to the input head.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMap
open IntegerMultiplication Code GeneratorSyntax CommonRegisters

noncomputable def body (c : Cmd) : Cmd :=
  splitRoot 0 (fun _ => give 0 false)
    ((move 0 1 2).join ((Prog.again 0).join ((move 1 0 2).join (c.join (pack 0)))))

noncomputable def program (c : Cmd) : Cmd := .tie (body c)

end EffectiveMap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective generation of binary column tables

One fixed command enumerates full-width addresses, preserving leading zeroes.
Another fixed command reads the binary digits of an address. Compiling a
parameterised lookup into this traversal requires only command composition
and a list map; the resulting command file is computed from the same parameter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveColumns
open IntegerMultiplication Code CommonRegisters GeneratorSyntax EffectiveTask Filter
open KernelSelectorAlign
open Adic

/-- The table program contains one fixed enumeration command and one compiled
list traversal. Its callback reads one full binary key and runs the supplied lookup. -/
noncomputable def tableCommand (generator reader lookup : Cmd) : Cmd :=
  generator.join (EffectiveMap.program (reader.join lookup))

end EffectiveColumns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectFinish
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled scalar coefficient tables on address-tagged row banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily RegisterSelect Filter
open KernelComputableDyadic (coefficient)
noncomputable abbrev Coeff := KernelComputableDyadic.Code
noncomputable abbrev Packet := List Tally × List (List Dusk.Pair)

noncomputable def finish (values : List Coeff) (p : Packet) : List (List Dusk.Pair) :=
  [(zipFair (tally 0) ([],[]) (p.1,p.2.headD [])).map fun t =>
    KernelScaleRecord.applyCoeff (coefficient (values.getD t.1.length KernelComputableDyadic.zero)) t.2]

noncomputable def unaryTag {n : ℕ} (k : Fin n) : Tally := tally k.val

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectCore
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linking a generated tag table to its physical scalar actions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily KernelPass Filter
open KernelPass.ComputableSyntax KernelScaleBank
open KernelScaleSpectator (expand)

noncomputable def tagParams (p : Params) : Tags := (p.1,arg p.2 0,p.2.2.1.tail)
noncomputable def test (p : Tags) := KernelComputableSelector.test (p.1+1) p.2.1 p.2.2

/-- A generated numeric tag table with its run contract on all widths. -/
noncomputable def TagRuns (p : Tags) (c : Cmd) :=
  TimedAt c (fun f => ((p.1+1)*f+1)*2^((p.1+1)*f)) (fun f => send (tally ((p.1+1)*f)))
    (fun f => send ((KernelSelector.addressColumns p.1 f).map (KernelScaleStream.tag (test p))))

/-- The core command sees the scale-specific shape header and the scalar
bank. Its syntax is independent of the descriptor or layout of its caller. -/
noncomputable def CoreRuns (p : Params) (c : Cmd) := ∀ {I F : Type} (L : Layout p.1 I F) (w : I → ℕ)
    (x y : ∀ i, F → Dusk.Grain (w i)),
    (∀ i, ∀ z ∈ L.rows i, KernelScaleRecord.applyCoeff
      (KernelComputableSelector.table p.2.2.2 (signature L (test (tagParams p)) i z))
      (Dusk.mark (x i z)) = Dusk.mark (y i z)) →
    TimedAt c (_root_.OAI.Computability.NearSquareRoot.KernelScaleBank.volume L w) (fun i => send (header L i,bank L x i)) (fun i => send (bank L y i))

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectRoute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generated scale commands in recursive routed packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshContext
open CommonRegisters GeneratorSyntax KernelEffectiveFamily Filter KernelPass KernelPass.ComputableSyntax

/-- The static prefix copies out the scale header while retaining the complete
routed header for return. Its type uses erased trees so its source is fixed. -/
noncomputable abbrev Routed := ((Tree × Tree) × Tree) × Tree

noncomputable def prepare (x : Routed) := (x.1,(x.1.1.2,x.2))

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The data transformation in the schoolbook fallback

The input words are most-significant-bit first. The iteration keeps the unconsumed
multiplier in that order and holds both the multiplicand and the accumulator in
little-endian order for P192's streaming adder. All three boundary operations
are programs of linear cost in the P192 stack language.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Remaining MSF bits, LE multiplicand, and fixed-width LE accumulator. -/
noncomputable abbrev State := Word × Word × Word

noncomputable def start (p : Word × Word) : State :=
  (p.2, p.1.reverse, fill false (ruler (p.1 ++ p.2)))

noncomputable def splitWord : Word → Bool × Word
  | [] => (false, [])
  | b :: l => (b, l)

theorem easy_splitWord : Easy splitWord := by
  have h : splitWord = (fun l => List.casesOn l (false, []) (fun b s => (b,s))) := by
    funext l; cases l <;> rfl
  rw [h]
  exact Easy.listCase (false, []) (Easy.identity (X := Bool × Word))

noncomputable def next (s : State) : State :=
  let p := splitWord s.1
  let term := bif p.1 then s.2.1 else []
  (p.2, s.2.1, resize (ruler s.2.2, add (false :: s.2.2, term)))

noncomputable def finish (s : State) : Word := s.2.2.reverse

theorem easy_start : Easy start := by unfold start; fun_prop

theorem easy_next : Easy next := by
  let digitAndTail := fun s : State => splitWord s.1
  have hd : Easy digitAndTail := Easy.fst.compose easy_splitWord
  have term : Easy (fun s : State => bif (digitAndTail s).1 then s.2.1 else []) :=
    (hd.fstCompose.pair (show Easy (fun s : State => s.2.1) by fun_prop)).compose
      (Easy.ifst (Easy.const []) Easy.identity)
  change Easy (fun s : State => ((digitAndTail s).2, s.2.1,
    resize (ruler s.2.2, add (false :: s.2.2, bif (digitAndTail s).1 then s.2.1 else []))))
  exact hd.sndCompose.pair ((show Easy (fun s : State => s.2.1) by fun_prop).pair
    (easy_resize ((show Easy (fun s : State => ruler s.2.2) by fun_prop).pair
      (easy_add ((show Easy (fun s : State => false :: s.2.2) by fun_prop).pair term)))))

theorem easy_finish : Easy finish := by unfold finish; fun_prop

/-- Boundary state after reading the multiplier prefix `p`. -/
noncomputable def stage (x : Word) (w : ℕ) (p s : Word) : State :=
  (s, x.reverse, phrase w (bitValue x * bitValue p))

theorem start_eq_stage (x y : Word) : start (x,y) = stage x (x.length+y.length) [] y := by
  unfold start stage
  congr 1
  congr 1
  apply word_inject
  · simp [fill_eq, phrase_length]
  · simp [fill_eq, bitValue]
    rw [value_phrase (by positivity)]

/-- At every iteration boundary the encoded state occupies at most `8n+5`
symbols for two `n`-bit inputs. -/
theorem size_stage {x p s : Word} {w n : ℕ}
    (hx : x.length ≤ n) (hs : s.length ≤ n) (hw : w ≤ 2*n) :
    Code.size (stage x w p s) ≤ 8*n+5 := by
  simp [stage,size_word,phrase_length]
  omega

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear-cost segments of the polynomial-time schoolbook candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

noncomputable def operandStream (x y : Word) : List Ltr := x.map Ltr.bit ++ .sep :: y.map Ltr.bit

noncomputable def boundary (x y : Word) (i : ℕ) : State := next^[i] (start (x,y))

noncomputable def encoded (s : State) : List Ltr := (send s).spell

theorem boundary_next (x y : Word) (i : ℕ) :
    boundary x y (i+1) = next (boundary x y i) := Function.iterate_succ_apply' ..

theorem encoded_head (s : State) : (encoded s).head? = some .node := rfl

theorem easy_program {X Y : Type} [Codec X] [Codec Y] {f : X → Y} (hf : Easy f) :
    ∃ c : Cmd, ∃ C : ℕ, ∀ x,
      ∃ t ≤ C * (size x + 1), Prog.Run [] c (raw (send x).spell) t
        (raw (send (f x)).spell) := by
  obtain ⟨c,C,hc⟩ := hf
  refine ⟨c,C,fun x => ?_⟩
  obtain ⟨t, ht, run⟩ := hc x [] (fun _ => [])
  exact ⟨t, ht, by simpa only [letters_pile_empty] using run⟩

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Truthful width-only physical budgets for the same file on all candidate tuples -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask
open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax

noncomputable def smallTrees : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => {.atom false,.atom true} ∪
      ((smallTrees n).product (smallTrees n)).image (fun p => .fork p.1 p.2)

theorem in_smallTrees (n : ℕ) (t : Tree) (small : t.count ≤ n) : t ∈ smallTrees n := by
  induction n generalizing t with
  | zero => have := t.count_pos; omega
  | succ n ih =>
    cases t with
    | atom b => cases b <;> simp [smallTrees]
    | fork a b =>
      change a.count+b.count+1 ≤ n+1 at small
      have ha := a.count_pos
      have hb := b.count_pos
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a,b),Finset.mem_product.mpr ⟨ih a (by omega),ih b (by omega)⟩,rfl⟩)

/-- Finite encoded inputs and outputs suffice even when the index carries
unbounded data invisible to the command. Its correctness already applies to every
environment and every register suffix. -/
theorem width_time {I : Type} (cmd : Cmd) (width : I → ℕ) (u v : I → Tree)
    (inCap outCap : ℕ → ℕ) (hin : ∀ j, (u j).count ≤ inCap (width j))
    (hout : ∀ j, (v j).count ≤ outCap (width j))
    (raw : ∀ i, ∃ t, ∀ env r, Fits env cmd (pile 0 (u i) r) (pile 0 (v i) r) t) :
    ∃ T : ℕ → ℕ, ∀ i env r, Fits env cmd (pile 0 (u i) r) (pile 0 (v i) r) (T (width i)) := by
  classical
  let present (n : ℕ) (a : Tree × Tree) := ∃ i, width i = n ∧ u i = a.1 ∧ v i = a.2
  let price (n : ℕ) (a : Tree × Tree) :=
    if h : present n a then (raw h.choose).choose else 0
  let pairs n := (smallTrees (inCap n)).product (smallTrees (outCap n))
  refine ⟨fun n => (pairs n).sup (price n),fun i env r => ?_⟩
  let a := (u i,v i)
  have presentHere : present (width i) a := ⟨i,rfl,rfl,rfl⟩
  have hit : a ∈ pairs (width i) := Finset.mem_product.mpr
    ⟨in_smallTrees _ _ (hin i),in_smallTrees _ _ (hout i)⟩
  have one := (raw presentHere.choose).choose_spec env r
  have upper := Finset.le_sup (f := price (width i)) hit
  have bound := one.mono (show _ ≤ (pairs (width i)).sup (price (width i)) by
    simpa only [price,dite_eq_left presentHere] using upper)
  exact (congrArg₂ (fun x y => Fits env cmd (pile 0 x r) (pile 0 y r)
    ((pairs (width i)).sup (price (width i)))) presentHere.choose_spec.2.1 presentHere.choose_spec.2.2).mp bound

/-- The generated file runs for every tuple. Above the good tuple's cutoff it
receives its separately proved fast bounds. Elsewhere an upper bound on the
literal running time and stack growth exists at every width. This case split
is used only to measure the already specified command. -/
theorem total_width_budgets {P : Type} [Primcodable P] {I : P → Type} (good : P → Prop)
    (cut : P → ℕ) (n : ∀ p, I p → ℕ) (u v : ∀ p, I p → Tree)
    (inCap outCap target : P → ℕ → ℕ)
    (hin : ∀ p i, (u p i).count ≤ inCap p (n p i)) (hout : ∀ p i, (v p i).count ≤ outCap p (n p i))
    (cmd : P → Cmd) (R : ℕ) (gen : Effective ltr cmd) (hR : 0 < R) (within : ∀ p, Within R (cmd p))
    (raw : ∀ p i, ∃ t, ∀ env r, Fits env (cmd p) (pile 0 (u p i) r) (pile 0 (v p i) r) t)
    (fast : ∀ p, good p → Runs (cmd p)
      (fun i : {i : I p // cut p ≤ n p i} => target p (n p i.val)) (fun i => n p i.val)
      (fun i => u p i.val) (fun i => v p i.val)) :
    ∃ arena clock : P → ℕ → ℕ,
      Family (fun p i => clock p (n p i)) (fun p i => arena p (n p i)) u v ∧
      (∀ p w, w ≤ arena p w ∧ arena p w ≤ clock p w) ∧
      ∀ p, good p → ∀ w ≥ cut p, arena p w = w ∧ clock p w = max w (target p w) := by
  classical
  choose T hr using fun p => width_time (cmd p) (n p) (u p) (v p) (inCap p) (outCap p)
    (hin p) (hout p) (raw p)
  let wide p w := w+inCap p w+T p w
  let arena p w := if good p ∧ cut p ≤ w then w else wide p w
  let clock p w := if good p ∧ cut p ≤ w then max w (target p w) else wide p w
  have slow (p : P) (i : I p) (env : Env) (r : Deck) (base : ℕ)
      (bound : ∀ a, (letters r a).length ≤ base) :
      BoundedFits env (cmd p) (pile 0 (u p i) r) (pile 0 (v p i) r) (wide p (n p i))
        (base+wide p (n p i)) (wide p (n p i)) := by
    apply BoundedFits.of_fits (hr p i env r) (cap := base+wide p (n p i)) (depth := wide p (n p i)) _ _ |>.mono
    · dsimp [wide]; omega
    · exact le_rfl
    · exact le_rfl
    · intro a
      by_cases eq : a=0
      · subst a; rw [letters_here,List.length_append,Tree.spell_length]
        have := hin p i
        have := bound 0
        dsimp [wide]; omega
      · rw [pile_far _ _ (Ne.symm eq)]
        have := bound a
        dsimp [wide]; omega
    · dsimp [wide]; omega
  refine ⟨arena,clock,⟨cmd,R,gen,hR,fun p => ⟨within p,?_⟩⟩,fun p w => ?_,fun p hg w hw => ?_⟩
  · by_cases hg : good p
    · obtain ⟨C,run⟩ := fast p hg
      refine ⟨C+1,fun i env r base bound => ?_⟩
      by_cases hw : cut p ≤ n p i
      · simp only [clock,arena,ite_eq_left (And.intro hg hw)]
        apply (run ⟨i,hw⟩ env r base bound).mono
        · exact Nat.mul_le_mul (Nat.le_succ C) (Nat.succ_le_succ (le_max_right ..))
        · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ C)) _
        · exact Nat.mul_le_mul_right _ (Nat.le_succ C)
      · simp only [clock,arena,hw,and_false,ite_false, if_false]
        apply (slow p i env r base bound).mono <;> simp [Nat.succ_mul] <;> omega
    · refine ⟨1,fun i env r base bound => ?_⟩
      simp only [clock,arena,hg,false_and,ite_false, if_false,one_mul]
      apply (slow p i env r base bound).mono <;> omega
  · dsimp [arena,clock,wide]
    split_ifs <;> exact ⟨by omega,by omega⟩
  · simp only [arena,clock,ite_eq_left (And.intro hg hw),and_self]

end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveRetain
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the short directory header through generated batch programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space
open InterchangeROMAddress.Affine

variable {P : Type} [Primcodable P] {I : P → Type}
variable {t s : ∀ p, I p → ℕ} {u v w z header : ∀ p, I p → Tree}

/-- Park a first field while a generated command acts on the second. Only the
parked field crosses the two auxiliary registers. -/
theorem Family.right (h : Family t s u v) (f : ∀ p, I p → Tree) :
    Family (fun p i => (f p i).count + t p i) (fun p i => s p i + (f p i).count)
      (fun p i => .fork (f p i) (u p i)) (fun p i => .fork (f p i) (v p i)) := by
  obtain ⟨c,R,e,_,hc⟩ := h
  exact ⟨_,max 3 R,KernelEffectiveFamily.effective_right e,by omega,fun p => ⟨
    KernelEffectiveFamily.within_right (le_max_left ..) (RegisterSelect.within_mono (le_max_right ..) _ (hc p).1),
    EffectiveBoundedTask.Runs.explicit_right (hc p).2 (f p)⟩⟩

theorem bare_count (x : Tree) :
    (letters (pile 0 x (fun _ => [])) 0).length = x.count := by
  rw [letters_here,List.length_append,Tree.spell_length]
  rfl

/-- Preserve the header consumed by a named command. The space of the original command
already covers the stored header, input and output, as witnessed by its endpoints. -/
theorem Runs.retainHeader {J : Type} {c : Cmd} {clock arena : J → ℕ} {h x y : J → Tree}
    (run : Runs c clock arena (fun i => .fork (h i) (x i)) y) :
    Runs (restoring c) (fun i => (h i).count + clock i) arena
      (fun i => .fork (h i) (x i)) (fun i => .fork (h i) (y i)) := by
  obtain ⟨C,hc⟩ := run
  refine ⟨100*(C+1),fun i env d b hd => ?_⟩
  let u : Usage := ⟨C*(clock i+1),C*(arena i+1),C*(arena i+1)⟩
  have inner := restoring_bounded c (h i) (x i) (y i) u env (hc i env) d b hd
  obtain ⟨_,_,bare⟩ := hc i env (fun _ => []) 0 (fun _ => le_rfl)
  have first := bare.start 0
  have last := bare.finish 0
  rw [bare_count, Nat.zero_add] at first last
  change ((h i).fork (x i)).count ≤ C*(arena i+1) at first
  have head : (h i).count ≤ C*(arena i+1) := by simp only [Tree.count] at first; omega
  have ht : 100*(C+1)*((h i).count + clock i+1) =
      100*(h i).count + 100*(clock i+1) + 100*C*(h i).count + 100*(C*(clock i+1)) := by ring
  have hs : 100*(C+1)*(arena i+1) = 100*(C*(arena i+1))+100*(arena i+1) := by ring
  apply inner.mono
  · simp only [restoreUsage,u,ht]
    omega
  · simp only [restoreUsage,u,hs,Nat.add_le_add_iff_left,max_le_iff]
    omega
  · simp only [restoreUsage,u,hs,max_le_iff]
    omega

theorem within_restoring {c : Cmd} {R : ℕ} (hR : 3 ≤ R) (hc : Within R c) : Within R (restoring c) := by
  simp [restoring,parkHeader,returnHeader,RegisterWitness.splitRoot_within,Within,clone,move,forward,
    forwardBody,flood,pack,give,hc]
  omega

end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationConjugateCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One emitted command for the three calls of a conjugated batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective.BatchCmd

open IntegerMultiplication Code EffectiveBoundedTask KernelEffectiveFamily CommonRegisters GeneratorSyntax
open InterchangeROMAddress.Affine PositionProgram Filter

noncomputable section

variable {I : Type} {t s : I → ℕ} {h fwd rev u v w z : I → Tree}
  {pre post rect : Cmd} {mid : Template} {a b : ℕ}

/-- The child endpoint bound also bounds the array parked during projection. -/
theorem projected {p c : Cmd} {key : I → Tree} (project : Runs p t s h key)
    (child : Runs c t s (fun i => .fork (key i) (u i)) v) :
    Runs ((leftCmd p).join c) t s (fun i => .fork (h i) (u i)) v := by
  have lifted : Runs (leftCmd p) t (fun i => s i+(u i).count)
      (fun i => .fork (h i) (u i)) (fun i => .fork (key i) (u i)) :=
    (
        Exists.intro (Classical.choose project + 8)
          fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
          let subcap := base + (u i).count + Classical.choose project * (s i + 1);
          let depth := (Classical.choose project + 8) * (s i + (u i).count + 1);
          let cap := base + depth;
          have sub :=
            Classical.choose_spec project i env (pile 0 (u i) r) (base + (u i).count)
              (Space.DeckCap.pile
                (have this := hr;
                this)
                0 (u i));
          id
            (fun
                (sub :
                  Space.BoundedFits env p (pile 0 (h i) (pile 0 (u i) r)) (pile 0 (key i) (pile 0 (u i) r))
                    (Classical.choose project * (t i + 1)) subcap (Classical.choose project * (s i + 1))) =>
              have headroom :=
                id
                  (id
                    (id
                      (Eq.mpr
                        (id
                          (congr
                            (congrArg LE.le
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrArg (HAdd.hAdd (base + (u i).count))
                                    (Eq.trans (Nat.mul_add (Classical.choose project) (s i) 1)
                                      (congrArg (HAdd.hAdd (Classical.choose project * s i))
                                        (Nat.mul_one (Classical.choose project))))))
                                1))
                            (congrArg (HAdd.hAdd base)
                              (Eq.trans (Nat.mul_add (Classical.choose project + 8) (s i + (u i).count) 1)
                                (congr
                                  (congrArg HAdd.hAdd
                                    (Eq.trans (Nat.mul_add (Classical.choose project + 8) (s i) (u i).count)
                                      (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose project) 8 (s i)))
                                        (Nat.add_mul (Classical.choose project) 8 (u i).count))))
                                  (Nat.mul_one (Classical.choose project + 8)))))))
                        ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + (u i).count + (Classical.choose project * s i + Classical.choose project) + 1 ≤ base + (Classical.choose project * s i + 8 * s i + (Classical.choose project * (u i).count + 8 * (u i).count) + (Classical.choose project + 8)))))));
              have ret :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose project) (s i) 1)
                                (congrArg (HAdd.hAdd (Classical.choose project * s i))
                                  (Nat.mul_one (Classical.choose project)))))
                            1))
                        (Eq.trans (Nat.mul_add (Classical.choose project + 8) (s i + (u i).count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose project + 8) (s i) (u i).count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose project) 8 (s i)))
                                  (Nat.add_mul (Classical.choose project) 8 (u i).count))))
                            (Nat.mul_one (Classical.choose project + 8))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose project * s i + Classical.choose project + 1 ≤ Classical.choose project * s i + 8 * s i + (Classical.choose project * (u i).count + 8 * (u i).count) + (Classical.choose project + 8))));
              have first :=
                Space.BoundedFits.mono sub le_rfl ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + 1 ≤ cap → subcap ≤ cap) headroom) le_rfl;
              Exists.casesOn sub
                fun (w : ℕ)
                  (h_1 :
                    w ≤ Classical.choose project * (t i + 1) ∧
                      Space.BoundedRun subcap (Classical.choose project * (s i + 1)) env p
                        (letters (pile 0 (h i) (pile 0 (u i) r))) w (letters (pile 0 (key i) (pile 0 (u i) r)))) =>
                And.casesOn h_1
                  fun (left : w ≤ Classical.choose project * (t i + 1))
                    (run :
                      Space.BoundedRun subcap (Classical.choose project * (s i + 1)) env p
                        (letters (pile 0 (h i) (pile 0 (u i) r))) w (letters (pile 0 (key i) (pile 0 (u i) r)))) =>
                  have initial := Space.BoundedRun.start run;
                  have finalCap := Space.BoundedRun.finish run;
                  have packRun :=
                    Space.BoundedFits.pack (key i) (u i) r 0 env
                      (Space.DeckCap.mono (Space.DeckCap.coverFork finalCap) headroom);
                  have paired :=
                    Space.BoundedFits.pair (Space.BoundedFits.join first packRun ret)
                      (Space.DeckCap.mono (Space.DeckCap.coverFork initial) headroom)
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose project * (s i + 1) + 1 ≤ depth → 1 ≤ depth) ret);
                  Space.BoundedFits.mono paired
                    (Eq.mpr
                      (id
                        (congrArg (fun (_a : ℕ) => Classical.choose project * (t i + 1) + 1 + 2 + 4 ≤ _a)
                          (Nat.add_mul (Classical.choose project) 8 (t i + 1))))
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose project * (t i + 1) + 1 + 2 + 4 ≤ Classical.choose project * (t i + 1) + 8 * (t i + 1))))
                    le_rfl le_rfl)
            sub)
  obtain ⟨C,run⟩ := child
  apply Runs.sequence (c := leftCmd p) _ (show Runs c t s _ _ from ⟨C,run⟩)
  apply lifted.bound 1 (C+1) (fun _ => by simp)
  intro i
  obtain ⟨_,_,bare⟩ := run i [] (fun _ => []) 0 (fun _ => le_rfl)
  have cap := bare.start 0
  rw [letters_here,List.length_append,Tree.spell_length] at cap
  change (key i).count+(u i).count+1+0 ≤ 0+C*(s i+1) at cap
  change s i+(u i).count+1 ≤ (C+1)*(s i+1)
  rw [Nat.succ_mul]
  omega

theorem retain {c : Cmd} (K : ℕ) (small : ∀ i, (h i).count ≤ K*(t i+1))
    (go : Runs c t s (fun i => .fork (h i) (u i)) v) :
    Runs (restoring c) t s (fun i => .fork (h i) (u i)) (fun i => .fork (h i) (v i)) := by
  apply go.retainHeader.bound (K+1) 1 _ (fun _ => by simp)
  intro i
  have bound := small i
  change (h i).count+t i+1 ≤ (K+1)*(t i+1)
  rw [Nat.succ_mul]
  omega

end
end Controlled.Effective.BatchCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationNativeFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One literal command for the two estimates on a native array operation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective.NativeFrame

open IntegerMultiplication Code EffectiveBoundedTask KernelEffectiveFamily PhysicalWalsh.AgendaOps Space

/-- The position and suffix rulers are parked while the variable rectangle command works
on the grouped records. Both cost estimates refer to this very command file. -/
noncomputable def wrap (pre post : Cmd) (body : Template) : Template :=
  .next (.fixed pre) (.next (.right body) (.fixed post))

variable {I : Type} {pre post c : Cmd} (body : Template)
  {src machine arg result dst : I → Tree} {a b v t s p q : I → ℕ}

/-- Composition with arbitrary budgets gives a finite trajectory at every executable
tuple, regardless of whether the prescribed reserve pays its fast running time. -/
theorem arbitrary
    (start : EffectiveBoundedTask.Runs pre a b src (fun i => .fork (machine i) (arg i)))
    (inside : EffectiveBoundedTask.Runs (body.eval c) t s arg result)
    (finish : EffectiveBoundedTask.Runs post p q (fun i => .fork (machine i) (result i)) dst) :
    ∃ T S : I → ℕ, EffectiveBoundedTask.Runs ((wrap pre post body).eval c) T S src dst := by
  have park : EffectiveBoundedTask.Runs (rightCmd (body.eval c)) (fun i => (machine i).count+t i)
      (fun i => s i+(machine i).count) (fun i => .fork (machine i) (arg i))
      (fun i => .fork (machine i) (result i)) :=
    (
        Exists.intro (Classical.choose inside + 100)
          fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
          let z := machine i;
          let subcap := base + z.count + Classical.choose inside * (s i + 1);
          let depth := (Classical.choose inside + 100) * (s i + z.count + 1);
          let cap := base + depth;
          have sub :=
            Classical.choose_spec inside i env (pile 1 z r) (base + z.count)
              (DeckCap.pile
                (have this := hr;
                this)
                1 z);
          id
            (fun
                (sub :
                  BoundedFits env (body.eval c) (pile 0 (arg i) (pile 1 z r)) (pile 0 (result i) (pile 1 z r))
                    (Classical.choose inside * (t i + 1)) subcap (Classical.choose inside * (s i + 1))) =>
              have run := (Exists.choose_spec sub).right;
              have initial := BoundedRun.start run;
              have finalCap := BoundedRun.finish run;
              have inputCap := initial;
              have outputCap := finalCap;
              have movedCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (arg i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      inputCap))
                  0 z;
              have backCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (result i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      outputCap))
                  0 z;
              have room :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrFun'
                                    (congrArg HAdd.hAdd
                                      (congrArg (HAdd.hAdd (base + z.count))
                                        (Eq.trans (Nat.mul_add (Classical.choose inside) (s i) 1)
                                          (congrArg (HAdd.hAdd (Classical.choose inside * s i))
                                            (Nat.mul_one (Classical.choose inside))))))
                                    z.count))
                                (42 * z.count)))
                            1))
                        (congrArg (HAdd.hAdd base)
                          (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i + z.count) 1)
                            (congr
                              (congrArg HAdd.hAdd
                                (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i) z.count)
                                  (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (s i)))
                                    (Nat.add_mul (Classical.choose inside) 100 z.count))))
                              (Nat.mul_one (Classical.choose inside + 100)))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + z.count + (Classical.choose inside * s i + Classical.choose inside) + z.count + 42 * z.count + 1 ≤ base + (Classical.choose inside * s i + 100 * s i + (Classical.choose inside * z.count + 100 * z.count) + (Classical.choose inside + 100)))));
              have hrmove :=
                id
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (42 * z.count + 1))
                        (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (s i)))
                                  (Nat.add_mul (Classical.choose inside) 100 z.count))))
                            (Nat.mul_one (Classical.choose inside + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * z.count + 1 ≤ Classical.choose inside * s i + 100 * s i + (Classical.choose inside * z.count + 100 * z.count) + (Classical.choose inside + 100))));
              have hrsub :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside) (s i) 1)
                                (congrArg (HAdd.hAdd (Classical.choose inside * s i)) (Nat.mul_one (Classical.choose inside)))))
                            1))
                        (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (s i)))
                                  (Nat.add_mul (Classical.choose inside) 100 z.count))))
                            (Nat.mul_one (Classical.choose inside + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose inside * s i + Classical.choose inside + 1 ≤ Classical.choose inside * s i + 100 * s i + (Classical.choose inside * z.count + 100 * z.count) + (Classical.choose inside + 100))));
              have out :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) z env (pile 0 (arg i) r)
                  movedCap
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → subcap + z.count + 42 * z.count ≤ cap)
                    room)
                  le_rfl;
              have back :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) z env (pile 0 (result i) r)
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                      (pile_comm 0 (result i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                    outputCap)
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap + 42 * z.count ≤ cap)
                    room hrsub)
                  le_rfl;
              have last :=
                BoundedFits.pack z (result i) r 0 env
                  (DeckCap.mono (DeckCap.coverFork backCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub));
              have first :=
                BoundedFits.mono sub le_rfl
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap ≤ cap)
                    room hrsub)
                  le_rfl;
              have joined :=
                BoundedFits.join
                  (Eq.mp
                    (congrArg
                      (fun (_a : Deck) =>
                        BoundedFits env (move 0 1 2) (pile 0 z (pile 0 (arg i) r)) _a (42 * z.count) cap (42 * z.count))
                      (pile_comm 1 z r 0 (arg i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    out)
                  (BoundedFits.join first
                    (BoundedFits.join
                      (Eq.mp
                        (congrArg
                          (fun (_a : Deck) =>
                            BoundedFits env (move 1 0 2) _a (pile 0 z (pile 0 (result i) r)) (42 * z.count) cap (42 * z.count))
                          (pile_comm 1 z r 0 (result i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                        back)
                      last hrmove)
                    hrsub)
                  hrmove;
              have all :=
                BoundedFits.pair joined
                  (DeckCap.mono (DeckCap.coverFork movedCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose inside * (s i + 1) + 1 ≤ depth → 1 ≤ depth) hrsub);
              BoundedFits.mono all
                (id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrArg (HAdd.hAdd (42 * (machine i).count))
                                    (congrFun'
                                      (congrArg HAdd.hAdd
                                        (congrFun'
                                          (congrArg HAdd.hAdd
                                            (Eq.trans (Nat.mul_add (Classical.choose inside) (t i) 1)
                                              (congrArg (HAdd.hAdd (Classical.choose inside * t i))
                                                (Nat.mul_one (Classical.choose inside)))))
                                          (42 * (machine i).count + 1 + 2)))
                                      2)))
                                2))
                            4))
                        (Eq.trans (Nat.mul_add (Classical.choose inside + 100) ((machine i).count + t i) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (machine i).count (t i))
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (machine i).count))
                                  (Nat.add_mul (Classical.choose inside) 100 (t i)))))
                            (Nat.mul_one (Classical.choose inside + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (machine i).count + (Classical.choose inside * t i + Classical.choose inside + (42 * (machine i).count + 1 + 2) + 2) + 2 + 4 ≤ Classical.choose inside * (machine i).count + 100 * (machine i).count + (Classical.choose inside * t i + 100 * t i) + (Classical.choose inside + 100)))))
                le_rfl le_rfl)
            sub)
  exact ⟨_,_,compose start (compose park finish)⟩

/-- On a fitted reserve the same instructions have linear overhead in the actual array
volume. A separate arena permits the caller to keep a larger correct budget. -/
theorem fitted
    (start : EffectiveBoundedTask.Runs pre v v src (fun i => .fork (machine i) (arg i)))
    (inside : EffectiveBoundedTask.Runs (body.eval c) t s arg result)
    (finish : EffectiveBoundedTask.Runs post v v (fun i => .fork (machine i) (result i)) dst)
    (small : ∀ i, (machine i).count ≤ 7*v i) (space : ∀ i, v i ≤ s i) :
    EffectiveBoundedTask.Runs ((wrap pre post body).eval c) (fun i => v i+t i) s src dst := by
  have park : EffectiveBoundedTask.Runs (rightCmd (body.eval c)) (fun i => (machine i).count+t i)
      (fun i => s i+(machine i).count) (fun i => .fork (machine i) (arg i))
      (fun i => .fork (machine i) (result i)) :=
    (
        Exists.intro (Classical.choose inside + 100)
          fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
          let z := machine i;
          let subcap := base + z.count + Classical.choose inside * (s i + 1);
          let depth := (Classical.choose inside + 100) * (s i + z.count + 1);
          let cap := base + depth;
          have sub :=
            Classical.choose_spec inside i env (pile 1 z r) (base + z.count)
              (DeckCap.pile
                (have this := hr;
                this)
                1 z);
          id
            (fun
                (sub :
                  BoundedFits env (body.eval c) (pile 0 (arg i) (pile 1 z r)) (pile 0 (result i) (pile 1 z r))
                    (Classical.choose inside * (t i + 1)) subcap (Classical.choose inside * (s i + 1))) =>
              have run := (Exists.choose_spec sub).right;
              have initial := BoundedRun.start run;
              have finalCap := BoundedRun.finish run;
              have inputCap := initial;
              have outputCap := finalCap;
              have movedCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (arg i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      inputCap))
                  0 z;
              have backCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (result i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      outputCap))
                  0 z;
              have room :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrFun'
                                    (congrArg HAdd.hAdd
                                      (congrArg (HAdd.hAdd (base + z.count))
                                        (Eq.trans (Nat.mul_add (Classical.choose inside) (s i) 1)
                                          (congrArg (HAdd.hAdd (Classical.choose inside * s i))
                                            (Nat.mul_one (Classical.choose inside))))))
                                    z.count))
                                (42 * z.count)))
                            1))
                        (congrArg (HAdd.hAdd base)
                          (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i + z.count) 1)
                            (congr
                              (congrArg HAdd.hAdd
                                (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i) z.count)
                                  (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (s i)))
                                    (Nat.add_mul (Classical.choose inside) 100 z.count))))
                              (Nat.mul_one (Classical.choose inside + 100)))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + z.count + (Classical.choose inside * s i + Classical.choose inside) + z.count + 42 * z.count + 1 ≤ base + (Classical.choose inside * s i + 100 * s i + (Classical.choose inside * z.count + 100 * z.count) + (Classical.choose inside + 100)))));
              have hrmove :=
                id
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (42 * z.count + 1))
                        (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (s i)))
                                  (Nat.add_mul (Classical.choose inside) 100 z.count))))
                            (Nat.mul_one (Classical.choose inside + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * z.count + 1 ≤ Classical.choose inside * s i + 100 * s i + (Classical.choose inside * z.count + 100 * z.count) + (Classical.choose inside + 100))));
              have hrsub :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside) (s i) 1)
                                (congrArg (HAdd.hAdd (Classical.choose inside * s i)) (Nat.mul_one (Classical.choose inside)))))
                            1))
                        (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (s i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (s i)))
                                  (Nat.add_mul (Classical.choose inside) 100 z.count))))
                            (Nat.mul_one (Classical.choose inside + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose inside * s i + Classical.choose inside + 1 ≤ Classical.choose inside * s i + 100 * s i + (Classical.choose inside * z.count + 100 * z.count) + (Classical.choose inside + 100))));
              have out :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) z env (pile 0 (arg i) r)
                  movedCap
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → subcap + z.count + 42 * z.count ≤ cap)
                    room)
                  le_rfl;
              have back :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) z env (pile 0 (result i) r)
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                      (pile_comm 0 (result i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                    outputCap)
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap + 42 * z.count ≤ cap)
                    room hrsub)
                  le_rfl;
              have last :=
                BoundedFits.pack z (result i) r 0 env
                  (DeckCap.mono (DeckCap.coverFork backCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub));
              have first :=
                BoundedFits.mono sub le_rfl
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap ≤ cap)
                    room hrsub)
                  le_rfl;
              have joined :=
                BoundedFits.join
                  (Eq.mp
                    (congrArg
                      (fun (_a : Deck) =>
                        BoundedFits env (move 0 1 2) (pile 0 z (pile 0 (arg i) r)) _a (42 * z.count) cap (42 * z.count))
                      (pile_comm 1 z r 0 (arg i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    out)
                  (BoundedFits.join first
                    (BoundedFits.join
                      (Eq.mp
                        (congrArg
                          (fun (_a : Deck) =>
                            BoundedFits env (move 1 0 2) _a (pile 0 z (pile 0 (result i) r)) (42 * z.count) cap (42 * z.count))
                          (pile_comm 1 z r 0 (result i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                        back)
                      last hrmove)
                    hrsub)
                  hrmove;
              have all :=
                BoundedFits.pair joined
                  (DeckCap.mono (DeckCap.coverFork movedCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose inside * (s i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose inside * (s i + 1) + 1 ≤ depth → 1 ≤ depth) hrsub);
              BoundedFits.mono all
                (id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrArg (HAdd.hAdd (42 * (machine i).count))
                                    (congrFun'
                                      (congrArg HAdd.hAdd
                                        (congrFun'
                                          (congrArg HAdd.hAdd
                                            (Eq.trans (Nat.mul_add (Classical.choose inside) (t i) 1)
                                              (congrArg (HAdd.hAdd (Classical.choose inside * t i))
                                                (Nat.mul_one (Classical.choose inside)))))
                                          (42 * (machine i).count + 1 + 2)))
                                      2)))
                                2))
                            4))
                        (Eq.trans (Nat.mul_add (Classical.choose inside + 100) ((machine i).count + t i) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose inside + 100) (machine i).count (t i))
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose inside) 100 (machine i).count))
                                  (Nat.add_mul (Classical.choose inside) 100 (t i)))))
                            (Nat.mul_one (Classical.choose inside + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (machine i).count + (Classical.choose inside * t i + Classical.choose inside + (42 * (machine i).count + 1 + 2) + 2) + 2 + 4 ≤ Classical.choose inside * (machine i).count + 100 * (machine i).count + (Classical.choose inside * t i + 100 * t i) + (Classical.choose inside + 100)))))
                le_rfl le_rfl)
            sub)
  apply (compose start (compose park finish)).bound 10 8
  · intro i
    have h := small i
    change v i+((machine i).count+t i+v i)+1 ≤ 10*(v i+t i+1)
    omega
  · intro i
    have h := small i
    have hv := space i
    change max (v i) (max (s i+(machine i).count) (v i))+1 ≤ 8*(s i+1)
    omega

end Controlled.Effective.NativeFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective register programs for a sequence of address permutations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PermutationSweep

open IntegerMultiplication Code Space Benes EffectiveBoundedTask

variable {P : Type} [Primcodable P] {X : P → Type}

section HalfStageCommand

variable {X : Type*} {E B V : X → Type*}
variable (w : (x : X) → B x → ℕ) (tables : (x : X) → E x → B x → RawTable)
variable (which : (x : X) → B x → ℕ) (half : X → Bool × ℕ)

/-- `halfStage` for the command that it builds. -/
theorem halfStage_run {cmd : Cmd} (batches : X → ℕ) (belongs : ∀ x b, which x b < batches x)
    (key : X → ℕ → Tree) (array : (x : X) → (PackedAddress (E x) (w x) → V x) → Tree)
    (v : (x : X) → PackedAddress (E x) (w x) → V x) (tick volume work : X → ℕ)
    (kernel : EffectiveBoundedTask.Runs cmd
      (fun z : (x : X) × Fin (batches x) × Equiv.Perm (PackedAddress (E x) (w x)) => tick z.1)
      (fun z => work z.1)
      (fun z => .fork (key z.1 z.2.1.val) (array z.1 (scatter z.2.2 (v z.1))))
      (fun z => array z.1 (scatter (batchStage (which z.1) (w z.1) (tables z.1) (half z.1) z.2.1.val)
        (scatter z.2.2 (v z.1)))))
    (directoryFits : ∀ x, (Task.forest (key x) (List.range (batches x))).count ≤ volume x)
    (arrayFits : ∀ x ψ, (array x (scatter ψ (v x))).count ≤ volume x) :
    EffectiveBoundedTask.Runs (RegisterTagFold.command cmd) (fun x => batches x*tick x+volume x) (fun x => volume x+work x)
      (fun x => .fork (Task.forest (key x) (List.range (batches x))) (array x (v x)))
      (fun x => array x (scatter (packedStage (w x) (tables x) (half x)) (v x))) := by
  let inj (z : (x : X) × {b // b ∈ List.range (batches x)} × Equiv.Perm (PackedAddress (E x) (w x))) :
      (x : X) × Fin (batches x) × Equiv.Perm (PackedAddress (E x) (w x)) :=
    ⟨z.1, ⟨z.2.1.val,List.mem_range.mp z.2.1.property⟩,z.2.2⟩
  have execute := Runs.explicit_run (fun x => List.range (batches x))
    (fun x => batchStage (which x) (w x) (tables x) (half x)) key array v tick volume work
    (Runs.explicit_on kernel inj) directoryFits arrayFits
  exact Runs.explicit_conform execute (fun _ => by simp) (fun _ => rfl) (fun _ => rfl)
    (fun x => congrArg (array x) (batchStage_run (which x) (w x) (tables x) (half x)
      (batches x) (belongs x) (v x)))

end HalfStageCommand

section Batches

variable {E B V : (p : P) → X p → Type}
variable (w : ∀ p (x : X p), B p x → ℕ) (tables : ∀ p (x : X p), E p x → B p x → RawTable)
variable (which : ∀ p (x : X p), B p x → ℕ) (half : ∀ p, X p → Bool × ℕ)

local notation "Address" => fun p x => PackedAddress (E p x) (w p x)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
/-- Emit the full packed half-stage from the batch command family. The emitter uses a
fixed wrapper, so the register bound is the larger of three and the child bound. -/
theorem halfStageFamily (batches : ∀ p, X p → ℕ) (belongs : ∀ p x b, which p x b < batches p x)
    (key : ∀ p, X p → ℕ → Tree) (array : ∀ p (x : X p), (Address p x → V p x) → Tree)
    (v : ∀ p (x : X p), Address p x → V p x) (tick volume work : ∀ p, X p → ℕ)
    (kernel : Family
      (fun p (z : (x : X p) × Fin (batches p x) × Equiv.Perm (Address p x)) => tick p z.1)
      (fun p z => work p z.1)
      (fun p z => .fork (key p z.1 z.2.1.val) (array p z.1 (scatter z.2.2 (v p z.1))))
      (fun p z => array p z.1 (scatter (batchStage (which p z.1) (w p z.1)
        (tables p z.1) (half p z.1) z.2.1.val) (scatter z.2.2 (v p z.1)))))
    (directoryFits : ∀ p x, (Task.forest (key p x) (List.range (batches p x))).count ≤ volume p x)
    (arrayFits : ∀ p x ψ, (array p x (scatter ψ (v p x))).count ≤ volume p x) :
    Family (fun p x => batches p x*tick p x+volume p x) (fun p x => volume p x+work p x)
      (fun p x => .fork (Task.forest (key p x) (List.range (batches p x))) (array p x (v p x)))
      (fun p x => array p x (scatter (packedStage (w p x) (tables p x) (half p x)) (v p x))) := by
  apply kernel.sweep
  intro p c contract
  exact halfStage_run (w p) (tables p) (which p) (half p) (batches p) (belongs p) (key p) (array p)
    (v p) (tick p) (volume p) (work p) contract (directoryFits p) (arrayFits p)

end Batches
end PermutationSweep

end NearSquareRoot
end Computability
end OAI
end


